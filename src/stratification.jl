"""
Categorical stratification of Bayesian networks via Catlab pullbacks and explicit
kernel-lifting templates.

A structural network `M` and a stratum topology `S` are typed over a shared base network
`B` via natural transformations `f_M : U(M) -> U(B)` and `f_S : U(S) -> U(B)` in the
unlabelled structural category of [`BayesNetStruct`](@ref) (forgetting names, positions and
references so that pullbacks never collide on attributes). The stratified network is the
genuine Catlab pullback `U(M) ×_{U(B)} U(S)`, re-labelled deterministically into a valid
`BayesNet` or `OpenBayesNet` with lifted interfaces and explicit stochastic kernel
templates (`:independent`, `:pooled`, `:conditional_coupling`).
"""

# Unlabelled structural schema
##############################

"""
    SchBayesNetStruct

Unlabelled structural schema of a Bayesian network: the exact four objects (`Variable`,
`State`, `Mechanism`, `Input`) and four homs (`state_variable`, `target`,
`input_mechanism`, `input_variable`) of `SchBayesNet`, with all attributes forgotten so
that Catlab pullbacks operate purely structurally.
"""
const SchBayesNetStruct = BasicSchema([:Variable, :State, :Mechanism, :Input],
                                      [(:state_variable, :State, :Variable),
                                       (:target, :Mechanism, :Variable),
                                       (:input_mechanism, :Input, :Mechanism),
                                       (:input_variable, :Input, :Variable)])

"""
    BayesNetStruct

Unlabelled ACSet type for [`SchBayesNetStruct`](@ref), with all four homs indexed.
Returned by [`unlabel_bayesnet`](@ref) and used as the ambient category for genuine
Catlab pullbacks in [`stratify`](@ref).
"""
@acset_type BayesNetStruct(SchBayesNetStruct;
                           index=[:state_variable, :target, :input_mechanism,
                                  :input_variable])

"""
    unlabel_bayesnet(bn::AbstractBayesNet) -> BayesNetStruct
    unlabel_bayesnet(o::OpenBayesNet) -> BayesNetStruct

Forget all attributes (names, positions and references) of `bn` (or the apex of `o`),
returning a [`BayesNetStruct`](@ref) with identical part numbering on all four objects
(`Variable`, `State`, `Mechanism`, `Input`).
"""
function unlabel_bayesnet(bn::AbstractBayesNet)
    s = BayesNetStruct()
    add_parts!(s, :Variable, nparts(bn, :Variable))
    add_parts!(s, :State, nparts(bn, :State);
               state_variable=collect(Int, subpart(bn, :state_variable)))
    add_parts!(s, :Mechanism, nparts(bn, :Mechanism);
               target=collect(Int, subpart(bn, :target)))
    add_parts!(s, :Input, nparts(bn, :Input);
               input_mechanism=collect(Int, subpart(bn, :input_mechanism)),
               input_variable=collect(Int, subpart(bn, :input_variable)))
    return s
end

unlabel_bayesnet(o::OpenBayesNetCospan) = unlabel_bayesnet(apex(o))

_base_bn(bn::AbstractBayesNet) = bn
_base_bn(o::OpenBayesNetCospan) = apex(o)

# Edge-type name registry (bounded FIFO keyed by objectid; avoids WeakRef on immutable ACSets)
##############################################################################################

const _BN_EDGE_TYPE_REGISTRY = Dict{UInt,Dict{Symbol,Int}}()
const _BN_EDGE_TYPE_ORDER = UInt[]
const _BN_EDGE_TYPE_LIMIT = 4096

function _register_bn_edge_types!(type_net::BayesNet, names::Dict{Symbol,Int})
    key = objectid(type_net)
    if !haskey(_BN_EDGE_TYPE_REGISTRY, key)
        push!(_BN_EDGE_TYPE_ORDER, key)
        if length(_BN_EDGE_TYPE_ORDER) > _BN_EDGE_TYPE_LIMIT
            delete!(_BN_EDGE_TYPE_REGISTRY, popfirst!(_BN_EDGE_TYPE_ORDER))
        end
    end
    _BN_EDGE_TYPE_REGISTRY[key] = copy(names)
    return type_net
end

function _bn_edge_type_map(type_net::BayesNet)
    return get(_BN_EDGE_TYPE_REGISTRY, objectid(type_net), Dict{Symbol,Int}())
end

function _resolve_edge_type_id(edge_map::AbstractDict{Symbol,Int}, key::Union{Symbol,Int},
                               max_id::Int, what::AbstractString)
    if key isa Int
        1 <= key <= max_id ||
            throw(ArgumentError("$what: edge id $key out of range 1:$max_id"))
        return key
    end
    haskey(edge_map, key) ||
        throw(ArgumentError("$what: unknown edge type :$key (known: $(sort!(collect(keys(edge_map)))))"))
    return edge_map[key]
end

# Typed networks and stratum topologies
#######################################

"""
    TypedBayesNet(network, type_net, type_map)

A Bayesian network (`BayesNet` or `OpenBayesNet`) typed over a base network `type_net`
via a natural `ACSetTransformation` `type_map : unlabel_bayesnet(network) ->
unlabel_bayesnet(type_net)`. The inner constructor verifies domain, codomain and
naturality on all four structural objects (`Variable`, `State`, `Mechanism`, `Input`).

Build instances ergonomically with [`bn_type_net`](@ref), [`typed_bayesnet`](@ref) and
[`stratum_bayesnet`](@ref).
"""
struct TypedBayesNet{N<:Union{BayesNet,OpenBayesNet},T<:ACSetTransformation}
    network::N
    type_net::BayesNet
    type_map::T
    function TypedBayesNet(network::N, type_net::BayesNet,
                           type_map::T) where {N<:Union{BayesNet,OpenBayesNet},
                                               T<:ACSetTransformation}
        expected_dom = unlabel_bayesnet(network)
        expected_codom = unlabel_bayesnet(type_net)
        dom(type_map) == expected_dom ||
            throw(ArgumentError("TypedBayesNet: dom(type_map) does not match unlabel_bayesnet(network)"))
        codom(type_map) == expected_codom ||
            throw(ArgumentError("TypedBayesNet: codom(type_map) does not match unlabel_bayesnet(type_net)"))
        is_natural(type_map) ||
            throw(ArgumentError("TypedBayesNet: type_map is not a natural transformation"))
        return new{N,T}(network, type_net, type_map)
    end
end

function Base.show(io::IO, tb::TypedBayesNet)
    bn = _base_bn(tb.network)
    kind = tb.network isa OpenBayesNetCospan ? "open" : "closed"
    return print(io, "TypedBayesNet(", kind, ", ", nparts(bn, :Variable), " variables -> ",
                 nparts(tb.type_net, :Variable), " types)")
end

function _normalize_edge_specs(variable_types::Vector{Symbol}, edge_types)
    if edge_types === nothing
        if length(variable_types) == 1
            t = only(variable_types)
            return Pair{Symbol,Pair{Symbol,Symbol}}[t => (t => t)]
        end
        specs = Pair{Symbol,Pair{Symbol,Symbol}}[]
        for t in variable_types
            push!(specs, t => (t => t))
        end
        for t1 in variable_types, t2 in variable_types
            t1 == t2 && continue
            push!(specs, Symbol(t1, :_to_, t2) => (t1 => t2))
        end
        return specs
    end
    specs = Pair{Symbol,Pair{Symbol,Symbol}}[]
    for entry in edge_types
        if entry isa Pair{Symbol,<:Pair{Symbol,Symbol}}
            push!(specs, entry.first => (entry.second.first => entry.second.second))
        elseif entry isa Pair{Symbol,Symbol}
            push!(specs, Symbol(entry.first, :_to_, entry.second) => entry)
        else
            throw(ArgumentError("bn_type_net: edge_types entries must be `name => (src => tgt)` or `src => tgt`, got $(repr(entry))"))
        end
    end
    return specs
end

"""
    bn_type_net(; variable_types = [:local], edge_types = nothing) -> BayesNet

Build a structural type network (base object of a stratification pullback) as a `BayesNet`.
Each variable type in `variable_types` receives one unit state `:_` and one mechanism
targeting it; each `edge_name => (src_type => tgt_type)` entry in `edge_types` adds a typed
`Input` edge from `src_type` into the mechanism of `tgt_type`. Parallel edges between the
same pair of variable types (such as `:within => (:local => :local)` and
`:coupled => (:local => :local)`) are distinct `Input` parts whose names are resolved by
[`typed_bayesnet`](@ref) and [`stratum_bayesnet`](@ref).

When `edge_types` is omitted and `variable_types = [:local]`, the single self-edge
`:local => (:local => :local)` is added.
"""
function bn_type_net(; variable_types::AbstractVector{Symbol}=[:local], edge_types=nothing)
    isempty(variable_types) &&
        throw(ArgumentError("bn_type_net: variable_types must be non-empty"))
    vtypes = collect(Symbol, variable_types)
    allunique(vtypes) ||
        throw(ArgumentError("bn_type_net: variable_types must be unique, got $vtypes"))
    specs = _normalize_edge_specs(vtypes, edge_types)
    type_net = BayesNet()
    mech_for = Dict{Symbol,Int}()
    for vt in vtypes
        v = add_variable!(type_net, vt; states=[:_])
        mech_for[vt] = add_mechanism!(type_net, v; name=Symbol(vt, "_mechanism"))
    end
    edge_ids = Dict{Symbol,Int}()
    for (ename, (src, tgt)) in specs
        haskey(edge_ids, ename) &&
            throw(ArgumentError("bn_type_net: duplicate edge type name :$ename"))
        has_variable(type_net, src) ||
            throw(ArgumentError("bn_type_net: edge :$ename references unknown source type :$src"))
        has_variable(type_net, tgt) ||
            throw(ArgumentError("bn_type_net: edge :$ename references unknown target type :$tgt"))
        eid = add_input!(type_net, mech_for[tgt], variable_id(type_net, src))
        edge_ids[ename] = eid
    end
    _register_bn_edge_types!(type_net, edge_ids)
    return type_net
end

function _default_type_var(type_net::AbstractBayesNet, default_variable_type)
    if default_variable_type !== nothing
        return variable_id(type_net, default_variable_type)
    end
    nparts(type_net, :Variable) == 1 && return 1
    has_variable(type_net, :local) && return variable_id(type_net, :local)
    return nothing
end

function _lookup_var_type(v::Int, vname::Symbol, variable_types)
    if variable_types isa AbstractDict
        haskey(variable_types, v) && return variable_types[v]
        haskey(variable_types, vname) && return variable_types[vname]
        return nothing
    elseif variable_types isa NamedTuple
        return haskey(variable_types, vname) ? getfield(variable_types, vname) : nothing
    end
    for (k, val) in variable_types
        (k == v || k === vname) && return val
    end
    return nothing
end

function _lookup_edge_override(e::Int, src_name::Symbol, tgt_name::Symbol, input_types)
    if input_types isa AbstractDict
        haskey(input_types, e) && return input_types[e]
        haskey(input_types, src_name => tgt_name) &&
            return input_types[src_name => tgt_name]
        haskey(input_types, (src_name, tgt_name)) &&
            return input_types[(src_name, tgt_name)]
        return nothing
    end
    for (k, val) in input_types
        if k == e || k == (src_name => tgt_name) || k == (src_name, tgt_name)
            return val
        end
    end
    return nothing
end

function _pick_matching_edge(candidates::Vector{Int}, edge_map::Dict{Symbol,Int},
                             default_edge_type, src_label::Symbol, tgt_label::Symbol,
                             what::AbstractString)
    isempty(candidates) &&
        throw(ArgumentError("$what: no matching edge from :$src_label to :$tgt_label in type_net"))
    length(candidates) == 1 && return only(candidates)
    if default_edge_type !== nothing
        eid = _resolve_edge_type_id(edge_map, default_edge_type, maximum(candidates), what)
        eid in candidates && return eid
    end
    for preferred in (:within, :local)
        if haskey(edge_map, preferred) && edge_map[preferred] in candidates
            return edge_map[preferred]
        end
    end
    rev = Dict(v => k for (k, v) in edge_map)
    names = [get(rev, c, c) for c in candidates]
    return throw(ArgumentError("$what: ambiguous parallel edges $names from :$src_label to :$tgt_label; specify input_types explicitly"))
end

"""
    typed_bayesnet(net::Union{BayesNet,OpenBayesNet}, type_net::BayesNet;
                   variable_types = Dict(), input_types = Dict(),
                   default_variable_type = nothing, default_edge_type = nothing) -> TypedBayesNet

Construct a [`TypedBayesNet`](@ref) typing `net` over `type_net` by building and validating
the exact natural `ACSetTransformation` on all four objects (`Variable`, `State`,
`Mechanism`, `Input`).

- `variable_types` maps variable names (or part ids) to type-variable names in `type_net`;
  unspecified variables default to `default_variable_type`, the unique variable of
  `type_net`, or `:local` when present.
- `input_types` maps `src_var => tgt_var` pairs (or `Input` part ids) to edge-type names
  (or `Input` part ids) in `type_net`; unspecified inputs default to the unique matching
  edge between their source and target variable types (or `:within` / `:local` among
  parallel self-type edges).
"""
function typed_bayesnet(net::Union{BayesNet,OpenBayesNet}, type_net::BayesNet;
                        variable_types=Dict{Symbol,Symbol}(), input_types=Dict(),
                        default_variable_type::Union{Nothing,Symbol}=nothing,
                        default_edge_type::Union{Nothing,Symbol,Int}=nothing)
    bn = _base_bn(net)
    def_vt = _default_type_var(type_net, default_variable_type)
    # Validate user-supplied variable_types keys when keyed by Symbol on uniquely named bn.
    if variable_types isa AbstractDict
        for k in keys(variable_types)
            k isa Symbol && !has_variable(bn, k) && throw(UnknownVariableError(k))
        end
    end
    vmap = Vector{Int}(undef, nparts(bn, :Variable))
    for v in parts(bn, :Variable)
        vname = variable_name(bn, v)
        assigned = _lookup_var_type(v, vname, variable_types)
        if assigned === nothing
            def_vt === nothing &&
                throw(ArgumentError("typed_bayesnet: variable :$vname has no assigned type and type_net has no unique default type"))
            vmap[v] = def_vt
        else
            vmap[v] = assigned isa Integer ? Int(assigned) : variable_id(type_net, assigned)
        end
    end

    # Map each state to the unique state of its variable's type in type_net.
    type_state = Dict{Int,Int}()
    for tv in parts(type_net, :Variable)
        sts = state_ids(type_net, tv)
        length(sts) == 1 ||
            throw(ArgumentError("typed_bayesnet: type variable :$(variable_name(type_net, tv)) must have exactly 1 unit state, got $(length(sts))"))
        type_state[tv] = only(sts)
    end
    smap = Int[type_state[vmap[subpart(bn, s, :state_variable)]] for s in parts(bn, :State)]

    # Map each mechanism to the unique mechanism of its target's type in type_net.
    type_mech = Dict{Int,Int}()
    for tv in parts(type_net, :Variable)
        ms = incident(type_net, tv, :target)
        if length(ms) == 1
            type_mech[tv] = only(ms)
        end
    end
    mmap = Vector{Int}(undef, nparts(bn, :Mechanism))
    for m in parts(bn, :Mechanism)
        tv = vmap[target(bn, m)]
        haskey(type_mech, tv) ||
            throw(ArgumentError("typed_bayesnet: type variable :$(variable_name(type_net, tv)) does not have a unique mechanism in type_net"))
        mmap[m] = type_mech[tv]
    end

    # Map each input to its assigned typed input edge in type_net.
    edge_map = _bn_edge_type_map(type_net)
    imap = Vector{Int}(undef, nparts(bn, :Input))
    for e in parts(bn, :Input)
        m = subpart(bn, e, :input_mechanism)
        sv = subpart(bn, e, :input_variable)
        tv = target(bn, m)
        src_t = vmap[sv]
        tgt_m = mmap[m]
        override = _lookup_edge_override(e, variable_name(bn, sv), variable_name(bn, tv),
                                         input_types)
        if override !== nothing
            eid = _resolve_edge_type_id(edge_map, override, nparts(type_net, :Input),
                                        "typed_bayesnet")
            subpart(type_net, eid, :input_variable) == src_t &&
            subpart(type_net, eid, :input_mechanism) == tgt_m ||
                throw(ArgumentError("typed_bayesnet: edge :$(variable_name(bn, sv)) => :$(variable_name(bn, tv)) is incompatible with assigned edge type $(repr(override))"))
            imap[e] = eid
        else
            candidates = Int[eB
                             for eB in parts(type_net, :Input)
                             if subpart(type_net, eB, :input_variable) == src_t &&
                subpart(type_net, eB, :input_mechanism) == tgt_m]
            imap[e] = _pick_matching_edge(candidates, edge_map, default_edge_type,
                                          variable_name(type_net, src_t),
                                          variable_name(type_net, vmap[tv]),
                                          "typed_bayesnet")
        end
    end

    f = ACSetTransformation((Variable=vmap, State=smap, Mechanism=mmap, Input=imap),
                            unlabel_bayesnet(bn), unlabel_bayesnet(type_net))
    return TypedBayesNet(net, type_net, f)
end

"""
    stratum_bayesnet(strata::AbstractVector{Symbol}, type_net::BayesNet;
                     coupling = Dict{Symbol,Vector{Pair{Symbol,Symbol}}}(),
                     shared_nodes = Pair{Symbol,Symbol}[], local_type = :local,
                     self_coupling = true) -> TypedBayesNet

Build a stratum topology as a [`TypedBayesNet`](@ref) over `type_net`.

Each stratum `k in strata` becomes a variable typed as `local_type` with one unit state `:_`
and one mechanism targeting it; each `node => var_type` in `shared_nodes` creates a
singleton (or explicitly typed) node mapped to `var_type`. Within-node self-edges `(u => u)`
are added for every self-typed edge in `type_net`, cross-stratum pairs `(u => v)` in
`coupling[edge_type]` are added on that edge type (alongside self-edges when
`self_coupling = true`), and cross-type edges (`src_type != tgt_type`) not listed in
`coupling` connect every node of `src_type` to every node of `tgt_type`.
"""
function stratum_bayesnet(strata::AbstractVector{Symbol}, type_net::BayesNet;
                          coupling::AbstractDict=Dict{Symbol,Vector{Pair{Symbol,Symbol}}}(),
                          shared_nodes::AbstractVector{<:Pair{Symbol,Symbol}}=Pair{Symbol,
                                                                                   Symbol}[],
                          local_type::Symbol=:local, self_coupling::Bool=true)
    allunique(strata) ||
        throw(ArgumentError("stratum_bayesnet: strata names must be unique, got $(collect(strata))"))
    has_variable(type_net, local_type) ||
        throw(ArgumentError("stratum_bayesnet: local_type :$local_type is not a variable of type_net"))
    local_tid = variable_id(type_net, local_type)

    node_specs = Pair{Symbol,Int}[k => local_tid for k in strata]
    seen_names = Set{Symbol}(strata)
    for (nname, vt) in shared_nodes
        nname in seen_names &&
            throw(ArgumentError("stratum_bayesnet: duplicate node name :$nname"))
        has_variable(type_net, vt) ||
            throw(ArgumentError("stratum_bayesnet: shared node :$nname references unknown type :$vt"))
        push!(seen_names, nname)
        push!(node_specs, nname => variable_id(type_net, vt))
    end
    isempty(node_specs) &&
        throw(ArgumentError("stratum_bayesnet: at least one stratum or shared node is required"))

    # Resolve type_net states and mechanisms.
    type_state = Dict{Int,Int}()
    type_mech = Dict{Int,Int}()
    for tv in parts(type_net, :Variable)
        sts = state_ids(type_net, tv)
        length(sts) == 1 ||
            throw(ArgumentError("stratum_bayesnet: type variable :$(variable_name(type_net, tv)) must have 1 unit state"))
        type_state[tv] = only(sts)
        ms = incident(type_net, tv, :target)
        length(ms) == 1 ||
            throw(ArgumentError("stratum_bayesnet: type variable :$(variable_name(type_net, tv)) must have 1 mechanism"))
        type_mech[tv] = only(ms)
    end

    # Resolve coupling keys to Input part ids in type_net.
    edge_map = _bn_edge_type_map(type_net)
    coupling_by_eid = Dict{Int,Vector{Pair{Symbol,Symbol}}}()
    for (k, pairs_) in coupling
        eid = _resolve_edge_type_id(edge_map, k, nparts(type_net, :Input),
                                    "stratum_bayesnet")
        coupling_by_eid[eid] = collect(Pair{Symbol,Symbol}, pairs_)
    end

    S = BayesNet()
    vmap = Int[]
    smap = Int[]
    mmap = Int[]
    imap = Int[]
    nodes_by_type = Dict{Int,Vector{Int}}()
    node_id = Dict{Symbol,Int}()
    node_type = Dict{Int,Int}()
    node_mech = Dict{Int,Int}()

    for (nname, tid) in node_specs
        v = add_variable!(S, nname; states=[:_])
        m = add_mechanism!(S, v; name=Symbol(nname, "_mechanism"))
        push!(vmap, tid)
        push!(smap, type_state[tid])
        push!(mmap, type_mech[tid])
        push!(get!(nodes_by_type, tid, Int[]), v)
        node_id[nname] = v
        node_type[v] = tid
        node_mech[v] = m
    end

    for eB in parts(type_net, :Input)
        src_t = subpart(type_net, eB, :input_variable)
        tgt_t = target(type_net, subpart(type_net, eB, :input_mechanism))
        edge_pairs = Tuple{Int,Int}[]
        seen_pairs = Set{Tuple{Int,Int}}()
        push_edge! = (u, v) -> begin
            if !((u, v) in seen_pairs)
                push!(seen_pairs, (u, v))
                push!(edge_pairs, (u, v))
            end
        end

        if haskey(coupling_by_eid, eB)
            if src_t == tgt_t && self_coupling
                for u in get(nodes_by_type, src_t, Int[])
                    push_edge!(u, u)
                end
            end
            for (uname, vname) in coupling_by_eid[eB]
                haskey(node_id, uname) ||
                    throw(ArgumentError("stratum_bayesnet: coupling references unknown node :$uname"))
                haskey(node_id, vname) ||
                    throw(ArgumentError("stratum_bayesnet: coupling references unknown node :$vname"))
                u, v = node_id[uname], node_id[vname]
                node_type[u] == src_t && node_type[v] == tgt_t ||
                    throw(ArgumentError("stratum_bayesnet: coupling :$uname => :$vname does not match edge types :$(variable_name(type_net, src_t)) => :$(variable_name(type_net, tgt_t))"))
                push_edge!(u, v)
            end
        elseif src_t == tgt_t
            for u in get(nodes_by_type, src_t, Int[])
                push_edge!(u, u)
            end
        else
            for u in get(nodes_by_type, src_t, Int[]), v in
                                                       get(nodes_by_type, tgt_t, Int[])

                push_edge!(u, v)
            end
        end

        for (u, v) in edge_pairs
            add_input!(S, node_mech[v], u)
            push!(imap, eB)
        end
    end

    f = ACSetTransformation((Variable=vmap, State=smap, Mechanism=mmap, Input=imap),
                            unlabel_bayesnet(S), unlabel_bayesnet(type_net))
    return TypedBayesNet(S, type_net, f)
end

# Pullback stratification helpers (shared with CategoricalInfluenceDiagrams)
############################################################################

_comp_vec(f::ACSetTransformation, ob::Symbol) = Vector{Int}(collect(components(f)[ob]))

function _singleton_types(type_ids::Vector{Int}, n_types::Int, type_names::Vector{Symbol})
    counts = zeros(Int, n_types)
    for t in type_ids
        counts[t] += 1
    end
    has_replicated = any(>(1), counts)
    singletons = Set{Int}()
    for t in 1:n_types
        counts[t] == 1 || continue
        if has_replicated || (n_types > 1 && type_names[t] !== :local)
            push!(singletons, t)
        end
    end
    return singletons
end

function _strat_var_name(base_name::Symbol, stratum_name::Symbol, sep::AbstractString,
                         collapsed::Bool)
    return collapsed ? base_name : Symbol(base_name, sep, stratum_name)
end

function _strat_mech_name(base_mname::Symbol, base_vname::Symbol, strat_vname::Symbol,
                          stratum_name::Symbol, sep::AbstractString, collapsed::Bool)
    collapsed && return base_mname
    if base_mname == Symbol(base_vname, "_mechanism")
        return Symbol(strat_vname, "_mechanism")
    end
    return Symbol(base_mname, sep, stratum_name)
end

function _strat_ref(ref, stratum_name::Symbol, sep::AbstractString, collapsed::Bool)
    (ref === nothing || ref isa NoRef || ref isa PointMassRef) && return ref
    collapsed && return ref
    if ref isa NamedRef
        return NamedRef(string(ref.id, sep, stratum_name))
    elseif ref isa PolicyRef
        return PolicyRef(Symbol(ref.decision, sep, stratum_name))
    end
    return ref
end

# Pull back an ordered list of base interface variable ids via (p1_V, p2_V) in
# deterministic stratum-major then interface order. Returns `(pb_ids, base_positions)` where
# `base_positions[k]` is the index in `base_ids` that produced `pb_ids[k]`.
function _lift_foot_ids(n_pb_vars::Int, p1_V::Vector{Int}, p2_V::Vector{Int},
                        base_ids::Vector{Int}, strata_order::Vector{Int})
    pair_to_pb = Dict{Tuple{Int,Int},Int}()
    for pv in 1:n_pb_vars
        pair_to_pb[(p1_V[pv], p2_V[pv])] = pv
    end
    out_ids = Int[]
    out_pos = Int[]
    for sv in strata_order
        for (idx, bv) in enumerate(base_ids)
            pv = get(pair_to_pb, (bv, sv), nothing)
            if pv !== nothing
                push!(out_ids, pv)
                push!(out_pos, idx)
            end
        end
    end
    return out_ids, out_pos
end

# StratifiedBayesNet and stratify
#################################

"""
    StratifiedBayesNet

Result of [`stratify`](@ref) on a Bayesian network or open Bayesian network:

- `network`: the stratified `BayesNet` or `OpenBayesNet` (validated when `validate = true`);
- `pullback_cone`: the Catlab limit cone returned by `pullback` on [`BayesNetStruct`](@ref);
- `proj1`, `proj2`: the two natural pullback projection `ACSetTransformation`s into
  `unlabel_bayesnet(model)` and `unlabel_bayesnet(strata)`;
- `type_net`: the common base type `BayesNet`;
- `variable_map`: maps `(base_var, stratum_node) => strat_var_name`;
- `mechanism_map`: maps `(base_mech, stratum_node) => strat_mech_name`;
- `sep`: separator string used when forming stratified names.
"""
struct StratifiedBayesNet{N<:Union{BayesNet,OpenBayesNet},L,P1<:ACSetTransformation,
                          P2<:ACSetTransformation}
    network::N
    pullback_cone::L
    proj1::P1
    proj2::P2
    type_net::BayesNet
    variable_map::Dict{Tuple{Symbol,Symbol},Symbol}
    mechanism_map::Dict{Tuple{Symbol,Symbol},Symbol}
    sep::String
end

function Base.show(io::IO, s::StratifiedBayesNet)
    bn = _base_bn(s.network)
    kind = s.network isa OpenBayesNetCospan ? "OpenBayesNet" : "BayesNet"
    return print(io, "StratifiedBayesNet(", kind, ": ", nparts(bn, :Variable),
                 " variables, ", nparts(bn, :Mechanism), " mechanisms)")
end

"""
    stratify(model::TypedBayesNet, strata::TypedBayesNet;
             sep = "_", validate = true, collapse_shared = true) -> StratifiedBayesNet
    stratify(net::Union{BayesNet,OpenBayesNet}, strata::TypedBayesNet,
             type_map; sep = "_", validate = true, collapse_shared = true) -> StratifiedBayesNet
    stratify(net::Union{BayesNet,OpenBayesNet}, strata::AbstractVector{Symbol};
             coupled_edges = Pair{Symbol,Symbol}[], coupling = Pair{Symbol,Symbol}[],
             shared_variables = Symbol[], sep = "_", validate = true,
             collapse_shared = true, self_coupling = true) -> StratifiedBayesNet
    stratify(model::BayesModel, strata_or_typed, args...;
             template = :independent, per_stratum = Dict(), weights = nothing,
             pool_fn = nothing, coupling_fn = nothing, coupling_strength = 0.5,
             note = "", atol = DEFAULT_ATOL, kwargs...) -> BayesModel

Stratify a Bayesian network, open Bayesian network, or `BayesModel` over a stratum topology
via a genuine Catlab pullback in [`BayesNetStruct`](@ref).

When `model.network` is an `OpenBayesNet`, its input and output interfaces are pulled back
along `proj1[:Variable]` in deterministic stratum-major then interface order; exogenous
input variables carry no mechanism in the base network and therefore receive no mechanism
in the pullback. When `collapse_shared = true` (default), variables typed over a singleton
shared type in `strata` retain their base name (falling back to `Symbol(v, sep, k)` if a
name collision would occur).

On a `BayesModel`, the syntax is stratified via the pullback, every bound kernel is lifted
via [`lift_kernels`](@ref) under `template`, and an immutable `ModelEvent(:stratify, ...)`
is appended to `history(result)`. See [`stratify_with_witness`](@ref) to obtain both the
stratified `BayesModel` and its [`StratifiedBayesNet`](@ref) pullback witness.
"""
function stratify(model::TypedBayesNet, strata::TypedBayesNet; sep::AbstractString="_",
                  validate::Bool=true, collapse_shared::Bool=true)
    codom(model.type_map) == codom(strata.type_map) ||
        throw(ArgumentError("stratify: model and strata must share the same structural type_net"))
    cat = infer_acset_cat(codom(model.type_map))
    pb = pullback[cat](model.type_map, strata.type_map)
    proj1, proj2 = legs(pb)
    P = apex(pb)

    base_bn = _base_bn(model.network)
    strata_bn = _base_bn(strata.network)
    type_net = model.type_net
    sep_str = String(sep)

    p1_V = _comp_vec(proj1, :Variable)
    p2_V = _comp_vec(proj2, :Variable)
    p1_S = _comp_vec(proj1, :State)
    p1_M = _comp_vec(proj1, :Mechanism)
    p2_M = _comp_vec(proj2, :Mechanism)
    p1_I = _comp_vec(proj1, :Input)
    p2_I = _comp_vec(proj2, :Input)

    strata_vtypes = _comp_vec(strata.type_map, :Variable)
    singleton_vtypes = collapse_shared ?
                       _singleton_types(strata_vtypes, nparts(type_net, :Variable),
                                        variable_names(type_net)) : Set{Int}()

    # Determine variable names (avoiding collisions when collapsing singleton shared types).
    nV = nparts(P, :Variable)
    var_collapsed = Vector{Bool}(undef, nV)
    var_names = Vector{Symbol}(undef, nV)
    for v in 1:nV
        sv = p2_V[v]
        var_collapsed[v] = strata_vtypes[sv] in singleton_vtypes
        var_names[v] = _strat_var_name(variable_name(base_bn, p1_V[v]),
                                       variable_name(strata_bn, sv), sep_str,
                                       var_collapsed[v])
    end
    # If collapsing a shared variable collided with another stratified variable name
    # (when base_bn itself had unique names), expand the colliding collapsed names.
    if collapse_shared && allunique(variable_names(base_bn)) && !allunique(var_names)
        counts = Dict{Symbol,Int}()
        for nm in var_names
            counts[nm] = get(counts, nm, 0) + 1
        end
        for v in 1:nV
            if var_collapsed[v] && counts[var_names[v]] > 1
                var_collapsed[v] = false
                var_names[v] = Symbol(variable_name(base_bn, p1_V[v]), sep_str,
                                      variable_name(strata_bn, p2_V[v]))
            end
        end
    end

    strat_bn = BayesNet()
    variable_map = Dict{Tuple{Symbol,Symbol},Symbol}()
    for v in 1:nV
        v1, v2 = p1_V[v], p2_V[v]
        add_part!(strat_bn, :Variable; variable_name=var_names[v],
                  space_ref=subpart(base_bn, v1, :space_ref))
        variable_map[(variable_name(base_bn, v1), variable_name(strata_bn, v2))] = var_names[v]
    end

    # States in exact pullback part-id order.
    nS = nparts(P, :State)
    for s in 1:nS
        s1 = p1_S[s]
        pv = subpart(P, s, :state_variable)
        add_part!(strat_bn, :State; state_variable=pv,
                  state_name=subpart(base_bn, s1, :state_name),
                  state_position=subpart(base_bn, s1, :state_position))
    end
    # Normalize state positions only if a custom stratum node carried >1 state.
    for v in 1:nV
        sids = collect(incident(strat_bn, v, :state_variable))
        positions = sort(Int[subpart(strat_bn, s, :state_position) for s in sids])
        if positions != 1:length(sids)
            sort!(sids; by=s -> (subpart(strat_bn, s, :state_position), s))
            for (pos, s) in enumerate(sids)
                set_subpart!(strat_bn, s, :state_position, pos)
            end
        end
    end

    # Mechanisms in exact pullback part-id order.
    nM = nparts(P, :Mechanism)
    mechanism_map = Dict{Tuple{Symbol,Symbol},Symbol}()
    for m in 1:nM
        m1, m2 = p1_M[m], p2_M[m]
        tv = subpart(P, m, :target)
        base_vname = variable_name(base_bn, p1_V[tv])
        base_mname = mechanism_name(base_bn, m1)
        stratum_name = variable_name(strata_bn, p2_V[tv])
        mname = _strat_mech_name(base_mname, base_vname, var_names[tv], stratum_name,
                                 sep_str, var_collapsed[tv])
        kref = _strat_ref(subpart(base_bn, m1, :kernel_ref), stratum_name, sep_str,
                          var_collapsed[tv])
        add_part!(strat_bn, :Mechanism; target=tv, mechanism_name=mname, kernel_ref=kref)
        mechanism_map[(base_mname, variable_name(strata_bn, target(strata_bn, m2)))] = mname
    end

    # Inputs in exact pullback part-id order, with canonical input_position per mechanism.
    nI = nparts(P, :Input)
    in_pos = Vector{Int}(undef, nI)
    for m in 1:nM
        eids = collect(incident(P, m, :input_mechanism))
        tgt_stratum = p2_V[subpart(P, m, :target)]
        sort!(eids;
              by=e -> (subpart(base_bn, p1_I[e], :input_position),
                       p2_V[subpart(P, e, :input_variable)] == tgt_stratum ? 0 : 1,
                       p2_V[subpart(P, e, :input_variable)],
                       subpart(strata_bn, p2_I[e], :input_position), e))
        for (pos, e) in enumerate(eids)
            in_pos[e] = pos
        end
    end
    for e in 1:nI
        add_part!(strat_bn, :Input; input_mechanism=subpart(P, e, :input_mechanism),
                  input_variable=subpart(P, e, :input_variable), input_position=in_pos[e])
    end

    if model.network isa OpenBayesNetCospan
        strata_order = collect(parts(strata_bn, :Variable))
        in_ids, _ = _lift_foot_ids(nV, p1_V, p2_V, input_variables(model.network),
                                   strata_order)
        out_ids, _ = _lift_foot_ids(nV, p1_V, p2_V, output_variables(model.network),
                                    strata_order)
        out_net = _open(strat_bn, in_ids, out_ids)
        validate &&
            BayesianNetworks.validate(out_net;
                                      unique_names=_unique_named(base_bn) &&
                                                   _unique_named(strata_bn))
        return StratifiedBayesNet(out_net, pb, proj1, proj2, type_net, variable_map,
                                  mechanism_map, sep_str)
    end

    if validate
        base_closed = isempty(exogenous(base_bn))
        BayesianNetworks.validate(strat_bn; closed=base_closed,
                                  unique_names=_unique_named(base_bn) &&
                                               _unique_named(strata_bn))
    end
    return StratifiedBayesNet(strat_bn, pb, proj1, proj2, type_net, variable_map,
                              mechanism_map, sep_str)
end

function stratify(net::Union{BayesNet,OpenBayesNet}, strata::TypedBayesNet,
                  type_map::ACSetTransformation; sep::AbstractString="_",
                  validate::Bool=true, collapse_shared::Bool=true)
    return stratify(TypedBayesNet(net, strata.type_net, type_map), strata; sep=sep,
                    validate=validate, collapse_shared=collapse_shared)
end

function stratify(net::Union{BayesNet,OpenBayesNet}, strata::TypedBayesNet,
                  type_spec::NamedTuple; sep::AbstractString="_", validate::Bool=true,
                  collapse_shared::Bool=true)
    vtypes = get(type_spec, :variable_types, Dict{Symbol,Symbol}())
    itypes = get(type_spec, :input_types, Dict())
    def_vt = get(type_spec, :default_variable_type, nothing)
    def_et = get(type_spec, :default_edge_type, nothing)
    tm = typed_bayesnet(net, strata.type_net; variable_types=vtypes, input_types=itypes,
                        default_variable_type=def_vt, default_edge_type=def_et)
    return stratify(tm, strata; sep=sep, validate=validate,
                    collapse_shared=collapse_shared)
end

function stratify(net::Union{BayesNet,OpenBayesNet}, strata::TypedBayesNet,
                  type_spec::AbstractDict; sep::AbstractString="_", validate::Bool=true,
                  collapse_shared::Bool=true)
    K = keytype(type_spec)
    if K <: Pair || (K === Any && !isempty(type_spec) && first(keys(type_spec)) isa Pair)
        tm = typed_bayesnet(net, strata.type_net; input_types=type_spec)
    else
        tm = typed_bayesnet(net, strata.type_net; variable_types=type_spec)
    end
    return stratify(tm, strata; sep=sep, validate=validate,
                    collapse_shared=collapse_shared)
end

function _fresh_shared_node_name(strata::AbstractVector{Symbol})
    candidate = :shared
    while candidate in strata
        candidate = Symbol(:_, candidate)
    end
    return candidate
end

function stratify(net::Union{BayesNet,OpenBayesNet}, strata::AbstractVector{Symbol};
                  coupled_edges::AbstractVector{<:Pair{Symbol,Symbol}}=Pair{Symbol,Symbol}[],
                  coupling::AbstractVector{<:Pair{Symbol,Symbol}}=Pair{Symbol,Symbol}[],
                  shared_variables::AbstractVector{Symbol}=Symbol[],
                  sep::AbstractString="_", validate::Bool=true, collapse_shared::Bool=true,
                  self_coupling::Bool=true)
    isempty(strata) && throw(ArgumentError("stratify: strata must be non-empty"))
    allunique(strata) ||
        throw(ArgumentError("stratify: strata names must be unique, got $(collect(strata))"))
    bn = _base_bn(net)
    for sv in shared_variables
        has_variable(bn, sv) || throw(UnknownVariableError(sv))
    end
    has_shared = !isempty(shared_variables)
    has_coupled = !isempty(coupled_edges) || !isempty(coupling)

    vtypes = has_shared ? [:local, :global] : [:local]
    etypes = Pair{Symbol,Pair{Symbol,Symbol}}[:within => (:local => :local)]
    has_coupled && push!(etypes, :coupled => (:local => :local))
    if has_shared
        push!(etypes, :global_to_local => (:global => :local))
        push!(etypes, :local_to_global => (:local => :global))
        push!(etypes, :global_within => (:global => :global))
    end
    type_net = bn_type_net(; variable_types=vtypes, edge_types=etypes)

    var_assign = Dict{Symbol,Symbol}(sv => :global for sv in shared_variables)
    in_assign = Dict{Pair{Symbol,Symbol},Symbol}(p => :coupled for p in coupled_edges)
    typed_model = typed_bayesnet(net, type_net; variable_types=var_assign,
                                 input_types=in_assign, default_variable_type=:local,
                                 default_edge_type=:within)

    coupling_dict = has_coupled ?
                    Dict{Symbol,Vector{Pair{Symbol,Symbol}}}(:coupled =>
                                                                 collect(Pair{Symbol,
                                                                              Symbol},
                                                                         coupling)) :
                    Dict{Symbol,Vector{Pair{Symbol,Symbol}}}()
    shared_nodes = has_shared ?
                   Pair{Symbol,Symbol}[_fresh_shared_node_name(strata) => :global] :
                   Pair{Symbol,Symbol}[]
    typed_strata = stratum_bayesnet(strata, type_net; coupling=coupling_dict,
                                    shared_nodes=shared_nodes, local_type=:local,
                                    self_coupling=self_coupling)
    return stratify(typed_model, typed_strata; sep=sep, validate=validate,
                    collapse_shared=collapse_shared)
end

# Explicit kernel-lifting templates
###################################

function _resolve_base_kernel(base_var::Symbol, stratum_k::Symbol, strat_var::Symbol,
                              kernels::AbstractDict{Symbol,<:FiniteKernel},
                              per_stratum::AbstractDict)
    if haskey(per_stratum, stratum_k) && per_stratum[stratum_k] isa AbstractDict &&
       haskey(per_stratum[stratum_k], base_var)
        return per_stratum[stratum_k][base_var]
    elseif haskey(per_stratum, (base_var, stratum_k))
        return per_stratum[(base_var, stratum_k)]
    elseif haskey(per_stratum, strat_var)
        return per_stratum[strat_var]
    elseif haskey(kernels, base_var)
        return kernels[base_var]
    end
    return throw(MissingKernelError(base_var, NoRef()))
end

function _resolve_pool_weights(group::Vector{Tuple{Int,Symbol,Symbol}}, base_p::Symbol,
                               stratum_k::Symbol, weights, T_base::Type, atol::Real)
    r = length(group)
    if r == 1
        return T_base <: Rational ? Rational{Int}[1 // 1] : Float64[1.0]
    end
    if weights === nothing
        return T_base <: Rational ? fill(1 // r, r) : fill(1.0 / r, r)
    end
    if weights isa AbstractVector{<:Real}
        length(weights) == r ||
            throw(ArgumentError("lift_kernels(:pooled): weights vector has length $(length(weights)), expected $r for parent :$base_p"))
        all(w -> isfinite(w) && w >= 0, weights) ||
            throw(ArgumentError("lift_kernels(:pooled): weights must be finite and nonnegative"))
        abs(sum(weights) - 1) <= atol ||
            throw(ArgumentError("lift_kernels(:pooled): weights vector must sum to 1 within atol=$atol, got $(sum(weights))"))
        return collect(weights)
    end
    if weights isa AbstractDict
        raw = Real[]
        for (_, p_stratum, p_name) in group
            w = if haskey(weights, (p_stratum => stratum_k))
                weights[p_stratum => stratum_k]
            elseif haskey(weights, (base_p, p_stratum))
                weights[(base_p, p_stratum)]
            elseif haskey(weights, p_name)
                weights[p_name]
            elseif haskey(weights, p_stratum)
                weights[p_stratum]
            else
                throw(ArgumentError("lift_kernels(:pooled): weights dict has no entry for stratum :$p_stratum (or parent :$p_name)"))
            end
            (isfinite(w) && w >= 0) ||
                throw(ArgumentError("lift_kernels(:pooled): weight $w for :$p_stratum must be finite and nonnegative"))
            push!(raw, w)
        end
        total = sum(raw)
        total > 0 ||
            throw(ArgumentError("lift_kernels(:pooled): weights for parent :$base_p must have positive sum"))
        if all(x -> x isa Union{Integer,Rational}, raw)
            tot_r = Rational(total)
            return [Rational(x) // tot_r for x in raw]
        end
        return Float64[Float64(x) / Float64(total) for x in raw]
    end
    return throw(ArgumentError("lift_kernels(:pooled): unsupported weights type $(typeof(weights))"))
end

function _apply_pool_fn(pool_fn, base_p::Symbol, state_tuple::Tuple)
    if applicable(pool_fn, state_tuple)
        return pool_fn(state_tuple)
    elseif applicable(pool_fn, base_p, state_tuple)
        return pool_fn(base_p, state_tuple)
    end
    return throw(ArgumentError("lift_kernels(:pooled): pool_fn could not be called with (states_tuple,) or (base_parent, states_tuple)"))
end

function _lift_kernels(bn::AbstractBayesNet,
                       variable_map::Dict{Tuple{Symbol,Symbol},Symbol},
                       kernels::AbstractDict{Symbol,<:FiniteKernel};
                       template::Symbol=:independent, per_stratum::AbstractDict=Dict(),
                       weights=nothing, pool_fn=nothing, coupling_fn=nothing,
                       coupling_strength::Real=0.5, atol::Real=DEFAULT_ATOL)
    template in (:independent, :pooled, :conditional_coupling) ||
        throw(ArgumentError("lift_kernels: unknown template :$template; expected :independent, :pooled, or :conditional_coupling"))
    if template === :conditional_coupling && coupling_fn === nothing
        (isfinite(coupling_strength) && 0 <= coupling_strength <= 1) ||
            throw(ArgumentError("lift_kernels(:conditional_coupling): coupling_strength must be in [0, 1], got $coupling_strength"))
    end

    rev_var = Dict{Symbol,Tuple{Symbol,Symbol}}(sv => key for (key, sv) in variable_map)
    out = Dict{Symbol,FiniteKernel}()

    for mech in mechanisms(bn)
        tid = target(bn, mech)
        strat_var = variable_name(bn, tid)
        haskey(rev_var, strat_var) ||
            throw(ArgumentError("lift_kernels: stratified variable :$strat_var missing from variable_map"))
        base_var, stratum_k = rev_var[strat_var]
        K_base = _resolve_base_kernel(base_var, stratum_k, strat_var, kernels, per_stratum)
        strat_pids = inputs(bn, mech)
        strat_paxes = FiniteAxis[axis(bn, p) for p in strat_pids]
        strat_dom = FiniteSpace(strat_paxes)
        strat_codom = syntax_space(bn, tid)

        # Direct pre-stratified override supplied in per_stratum.
        if K_base.dom == strat_dom && K_base.codom == strat_codom
            out[strat_var] = FiniteKernel(strat_dom, strat_codom, copy(K_base.table);
                                          atol=atol, name=strat_var)
            continue
        end

        K_base.codom.axes[1].labels == strat_codom.axes[1].labels ||
            throw(KernelBindingError(strat_var, :codom, strat_codom, K_base.codom))

        base_paxes = factors(K_base.dom)
        base_parents = Symbol[a.name for a in base_paxes]
        groups = Dict{Symbol,Vector{Tuple{Int,Symbol,Symbol}}}()
        for (j, pid) in enumerate(strat_pids)
            pname = variable_name(bn, pid)
            bp, p_stratum = rev_var[pname]
            push!(get!(groups, bp, Tuple{Int,Symbol,Symbol}[]), (j, p_stratum, pname))
        end

        if Set(keys(groups)) != Set(base_parents)
            throw(ArgumentError("lift_kernels: stratified variable :$strat_var has base parents $(sort!(collect(keys(groups)))) but kernel for :$base_var expects $(sort!(copy(base_parents)))"))
        end

        n_out = length(strat_codom)
        strat_pdims = Tuple(length(a) for a in strat_paxes)
        is_uncoupled = all(bp -> length(groups[bp]) == 1, base_parents)

        if template === :independent
            if !is_uncoupled
                multi = [bp for bp in base_parents if length(groups[bp]) > 1]
                throw(ArgumentError("lift_kernels(:independent): stratified variable :$strat_var has multiple stratum copies for base parent(s) $multi; use template=:pooled or template=:conditional_coupling"))
            end
            perm = Int[only(groups[bp])[1] for bp in base_parents]
            if perm == collect(1:length(perm))
                table = copy(K_base.table)
            else
                table = permutedims(K_base.table, (1, (1 .+ invperm(perm))...))
            end
            out[strat_var] = FiniteKernel(strat_dom, strat_codom, table; atol=atol,
                                          name=strat_var)

        elseif template === :pooled
            if pool_fn !== nothing
                T_el = eltype(K_base.table)
                table = Array{T_el}(undef, (n_out, strat_pdims...))
                for ci in CartesianIndices(strat_pdims)
                    base_idx = ntuple(length(base_parents)) do b
                        bp = base_parents[b]
                        g = groups[bp]
                        if length(g) == 1
                            return ci[only(g)[1]]
                        end
                        st_tuple = ntuple(c -> strat_paxes[g[c][1]].labels[ci[g[c][1]]],
                                          length(g))
                        pooled_label = _apply_pool_fn(pool_fn, bp, st_tuple)
                        pooled_label isa Symbol ||
                            throw(ArgumentError("lift_kernels(:pooled): pool_fn must return a state Symbol for :$bp, got $(repr(pooled_label))"))
                        return label_index(base_paxes[b], pooled_label)
                    end
                    table[:, ci] = K_base.table[:, base_idx...]
                end
                out[strat_var] = FiniteKernel(strat_dom, strat_codom, table; atol=atol,
                                              name=strat_var)
            else
                weight_vecs = [_resolve_pool_weights(groups[bp], bp, stratum_k, weights,
                                                     eltype(K_base.table), atol)
                               for bp in base_parents]
                T_el = isempty(weight_vecs) ? eltype(K_base.table) :
                       promote_type(eltype(K_base.table), map(eltype, weight_vecs)...)
                table = zeros(T_el, (n_out, strat_pdims...))
                if isempty(base_parents)
                    table .= K_base.table
                else
                    choice_ranges = Tuple(1:length(groups[bp]) for bp in base_parents)
                    for ci in CartesianIndices(strat_pdims)
                        col = zeros(T_el, n_out)
                        for ch in CartesianIndices(choice_ranges)
                            w = one(T_el)
                            for b in eachindex(base_parents)
                                w *= weight_vecs[b][ch[b]]
                            end
                            iszero(w) && continue
                            base_idx = ntuple(b -> ci[groups[base_parents[b]][ch[b]][1]],
                                              length(base_parents))
                            @inbounds for s in 1:n_out
                                col[s] += w * K_base.table[s, base_idx...]
                            end
                        end
                        table[:, ci] = col
                    end
                end
                out[strat_var] = FiniteKernel(strat_dom, strat_codom, table; atol=atol,
                                              name=strat_var)
            end

        elseif template === :conditional_coupling
            if coupling_fn !== nothing
                # Determine local representative index per base parent.
                local_pos = Int[]
                for bp in base_parents
                    g = groups[bp]
                    loc_i = findfirst(entry -> entry[2] == stratum_k, g)
                    push!(local_pos, loc_i === nothing ? g[1][1] : g[loc_i][1])
                end
                table = zeros(Float64, (n_out, strat_pdims...))
                for ci in CartesianIndices(strat_pdims)
                    pdict = Dict{Symbol,Symbol}(strat_paxes[j].name =>
                                                    strat_paxes[j].labels[ci[j]]
                                                for j in eachindex(strat_paxes))
                    base_idx = ntuple(b -> ci[local_pos[b]], length(base_parents))
                    base_probs = collect(Float64, K_base.table[:, base_idx...])
                    probs = coupling_fn(stratum_k, base_var, pdict, base_probs)
                    length(probs) == n_out ||
                        throw(ArgumentError("lift_kernels(:conditional_coupling): coupling_fn returned $(length(probs)) probabilities for :$strat_var, expected $n_out"))
                    table[:, ci] = probs
                end
                out[strat_var] = FiniteKernel(strat_dom, strat_codom, table; atol=atol,
                                              name=strat_var)
            else
                # Explicit mixture: (1 - α) * K_local + α * K_neighbor_avg
                α = coupling_strength
                local_entries = Vector{Union{Nothing,Int}}(undef, length(base_parents))
                nbr_entries = Vector{Vector{Int}}(undef, length(base_parents))
                has_any_neighbor = false
                has_all_local = true
                for (b, bp) in enumerate(base_parents)
                    g = groups[bp]
                    loc_idx = findfirst(entry -> entry[2] == stratum_k, g)
                    if loc_idx !== nothing
                        local_entries[b] = g[loc_idx][1]
                        nbrs = Int[entry[1] for (i, entry) in enumerate(g) if i != loc_idx]
                        nbr_entries[b] = nbrs
                        isempty(nbrs) || (has_any_neighbor = true)
                    elseif length(g) == 1
                        # Singleton shared parent (e.g. global variable): shared by local & neighbor.
                        local_entries[b] = g[1][1]
                        nbr_entries[b] = Int[]
                    else
                        # Pure cross-stratum parent with no local copy.
                        local_entries[b] = nothing
                        has_all_local = false
                        nbr_entries[b] = Int[entry[1] for entry in g]
                        has_any_neighbor = true
                    end
                end

                T_el = if eltype(K_base.table) <: Rational &&
                          α isa Union{Integer,Rational}
                    promote_type(eltype(K_base.table), typeof(α), Rational{Int})
                else
                    promote_type(eltype(K_base.table), Float64)
                end
                table = zeros(T_el, (n_out, strat_pdims...))

                if isempty(base_parents)
                    table .= K_base.table
                elseif !has_any_neighbor
                    for ci in CartesianIndices(strat_pdims)
                        base_idx = ntuple(b -> ci[local_entries[b]::Int],
                                          length(base_parents))
                        table[:, ci] = K_base.table[:, base_idx...]
                    end
                else
                    nbr_choices = [isempty(nbr_entries[b]) ? Int[local_entries[b]::Int] :
                                   nbr_entries[b] for b in eachindex(base_parents)]
                    n_nbr_combos = prod(length, nbr_choices)
                    inv_n = T_el <: Rational ? (1 // n_nbr_combos) : (1.0 / n_nbr_combos)
                    α_t = convert(T_el, α)
                    one_minus_α = one(T_el) - α_t
                    choice_ranges = Tuple(1:length(c) for c in nbr_choices)

                    for ci in CartesianIndices(strat_pdims)
                        nbr_avg = zeros(T_el, n_out)
                        for ch in CartesianIndices(choice_ranges)
                            base_idx = ntuple(b -> ci[nbr_choices[b][ch[b]]],
                                              length(base_parents))
                            @inbounds for s in 1:n_out
                                nbr_avg[s] += inv_n * K_base.table[s, base_idx...]
                            end
                        end
                        if has_all_local
                            loc_idx = ntuple(b -> ci[local_entries[b]::Int],
                                             length(base_parents))
                            @inbounds for s in 1:n_out
                                table[s, ci] = one_minus_α * K_base.table[s, loc_idx...] +
                                               α_t * nbr_avg[s]
                            end
                        else
                            table[:, ci] = nbr_avg
                        end
                    end
                end
                out[strat_var] = FiniteKernel(strat_dom, strat_codom, table; atol=atol,
                                              name=strat_var)
            end
        end
    end
    return out
end

function _extract_model_kernels(m::BayesModel)
    bn = syntax(m)
    ks = Dict{Symbol,FiniteKernel}()
    for mech in mechanisms(bn)
        k = resolve_kernel(bn, mech, kernels(m))
        k === nothing && continue
        ks[variable_name(bn, target(bn, mech))] = k
    end
    return ks
end

"""
    lift_kernels(strat::StratifiedBayesNet, kernels::AbstractDict{Symbol,<:FiniteKernel};
                 template = :independent, per_stratum = Dict(), weights = nothing,
                 pool_fn = nothing, coupling_fn = nothing, coupling_strength = 0.5,
                 atol = DEFAULT_ATOL) -> Dict{Symbol,FiniteKernel}
    lift_kernels(strat::StratifiedBayesNet, m::BayesModel; kwargs...) -> Dict{Symbol,FiniteKernel}

Lift base conditional probability kernels onto the stratified mechanisms of `strat` using
one of three explicit templates, validating that every output kernel is a normalised
`FiniteKernel` matching the exact stratified parent axis order:

- `:independent`: each stratified variable `(v, k)` receives its local kernel (or a
  stratum-specific override from `per_stratum`). Throws `ArgumentError` if coupling created
  multiple stratum copies of a base parent.
- `:pooled`: when a mechanism receives multiple stratum copies of a base parent `p`, either
  applies deterministic `pool_fn` to map the tuple of parent states across strata to a base
  state of `p`, or forms a convex mixture across copies weighted by `weights` (default
  uniform `1/r`).
- `:conditional_coupling`: either calls `coupling_fn(stratum_k, base_var,
  parent_state_dict, base_local_probs)` and validates stochasticity, or forms the explicit
  convex mixture `(1 - α) * K_local + α * K_neighbor_avg` with `α = coupling_strength` in
  `[0, 1]`.
"""
function lift_kernels(strat::StratifiedBayesNet,
                      kernels::AbstractDict{Symbol,<:FiniteKernel}; kwargs...)
    return _lift_kernels(_base_bn(strat.network), strat.variable_map, kernels; kwargs...)
end

function lift_kernels(strat::StratifiedBayesNet, m::BayesModel; kwargs...)
    return lift_kernels(strat, _extract_model_kernels(m); kwargs...)
end

# Model-level stratification
############################

"""
    stratify_with_witness(model::BayesModel, strata_or_typed, args...;
                          template = :independent, per_stratum = Dict(), weights = nothing,
                          pool_fn = nothing, coupling_fn = nothing,
                          coupling_strength = 0.5, note = "", atol = DEFAULT_ATOL,
                          kwargs...) -> Tuple{BayesModel, StratifiedBayesNet}

Stratify `model` and return both the stratified `BayesModel` (with lifted kernels, lifted
evidence and a `:stratify` `ModelEvent` appended to `history`) and its
[`StratifiedBayesNet`](@ref) pullback witness.
"""
function stratify_with_witness(model::BayesModel, strata_or_typed, args...;
                               template::Symbol=:independent,
                               per_stratum::AbstractDict=Dict(), weights=nothing,
                               pool_fn=nothing, coupling_fn=nothing,
                               coupling_strength::Real=0.5, note::AbstractString="",
                               atol::Real=DEFAULT_ATOL, kwargs...)
    strat = stratify(syntax(model), strata_or_typed, args...; kwargs...)
    strat_bn = strat.network
    strat_model = BayesModel(strat_bn)

    base_ks = _extract_model_kernels(model)
    if !isempty(base_ks) && has_semantics(model)
        lifted = lift_kernels(strat, base_ks; template=template, per_stratum=per_stratum,
                              weights=weights, pool_fn=pool_fn, coupling_fn=coupling_fn,
                              coupling_strength=coupling_strength, atol=atol)
        for mech in mechanisms(strat_bn)
            kernel_ref(strat_bn, mech) isa PointMassRef && continue
            vname = variable_name(strat_bn, target(strat_bn, mech))
            haskey(lifted, vname) || continue
            strat_model = bind_kernel(strat_model, vname => lifted[vname]; atol=atol)
        end
    end

    # Lift evidence on base variables onto their stratified copies.
    if !isempty(evidence(model))
        ev_pairs = Pair{Symbol,Symbol}[]
        for ((bv, _), sv) in strat.variable_map
            haskey(evidence(model), bv) && push!(ev_pairs, sv => evidence(model)[bv])
        end
        sort!(ev_pairs; by=first)
        isempty(ev_pairs) || (strat_model = observe(strat_model, ev_pairs))
    end

    default_note = "stratified via pullback (template=$(template), " *
                   "variables=$(nparts(strat_bn, :Variable)), " *
                   "mechanisms=$(nparts(strat_bn, :Mechanism)))"
    ev_note = isempty(note) ? default_note : String(note)
    ev = ModelEvent(:stratify, :network, nothing, nothing; note=ev_note)
    strat_model = _with(strat_model; history=vcat(history(model), [ev]))
    validate(strat_model; closed=isempty(exogenous(strat_bn)),
             semantics=has_semantics(model), atol=atol)
    return strat_model, strat
end

function stratify(model::BayesModel, strata_or_typed, args...; kwargs...)
    return first(stratify_with_witness(model, strata_or_typed, args...; kwargs...))
end
