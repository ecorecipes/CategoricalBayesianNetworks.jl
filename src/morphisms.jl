"""
First-class morphisms between Bayesian networks ([`BayesNetMorphism`](@ref)) and functorial
stochastic kernel pushforward ([`pushforward_kernels`](@ref), [`pushforward`](@ref)).

A `BayesNetMorphism` wraps a natural `ACSetTransformation` between the unlabelled
4-sort structural ACSets ([`BayesNetStruct`](@ref): `Variable`, `State`, `Mechanism`,
`Input`) together with explicit `variable_map` and `state_maps` dictionaries. Operating on
[`SchBayesNetStruct`](@ref) lets morphisms represent exact variable/mechanism/input
homomorphisms, variable renamings and embeddings, and surjective state coarsenings
`S_X ↠ S_Y` cleanly while preserving full ACSet naturality.
"""

# Structural component helpers
##############################

const _BN_STRUCT_OBS = (:Variable, :State, :Mechanism, :Input)

function _struct_components(f::ACSetTransformation, obs::Tuple{Vararg{Symbol}})
    return Tuple(_comp_vec(f, ob) for ob in obs)
end

function _normalize_symbol_pairs(mapping, what::AbstractString)
    mapping === nothing && return Dict{Symbol,Symbol}()
    out = Dict{Symbol,Symbol}()
    for entry in mapping
        entry isa Pair{Symbol,Symbol} ||
            throw(ArgumentError("$what: entries must be `Symbol => Symbol`, got $(repr(entry))"))
        k, v = entry.first, entry.second
        haskey(out, k) && out[k] != v &&
            throw(ArgumentError("$what: conflicting mappings for :$k (:$v vs :$(out[k]))"))
        out[k] = v
    end
    return out
end

function _normalize_state_map_entry(src_states::Vector{Symbol}, dst_states::Vector{Symbol},
                                    src_vname::Symbol, dst_vname::Symbol, entry,
                                    what::AbstractString)
    dst_set = Set(dst_states)
    src_set = Set(src_states)
    out = Dict{Symbol,Symbol}()
    if entry === nothing
        for s in src_states
            s in dst_set ||
                throw(ArgumentError("$what: state :$s of :$src_vname is absent from codomain variable :$dst_vname (states $(dst_states)); supply state_maps explicitly"))
            out[s] = s
        end
        return out
    elseif entry isa AbstractDict || entry isa AbstractVector
        for pair in entry
            pair isa Pair{Symbol,Symbol} ||
                throw(ArgumentError("$what: state map for :$src_vname must map Symbol => Symbol, got $(repr(pair))"))
            k, v = pair.first, pair.second
            k in src_set || throw(UnknownStateError(src_vname, k))
            v in dst_set || throw(UnknownStateError(dst_vname, v))
            haskey(out, k) && out[k] != v &&
                throw(ArgumentError("$what: conflicting state mapping for :$src_vname.:$k"))
            out[k] = v
        end
        for s in src_states
            haskey(out, s) ||
                throw(ArgumentError("$what: state_maps[:$src_vname] omits source state :$s"))
        end
        return out
    elseif entry isa Function
        for s in src_states
            v = entry(s)
            v isa Symbol ||
                throw(ArgumentError("$what: state map function for :$src_vname must return a Symbol, got $(repr(v))"))
            v in dst_set || throw(UnknownStateError(dst_vname, v))
            out[s] = v
        end
        return out
    end
    throw(ArgumentError("$what: unsupported state_maps entry type $(typeof(entry)) for :$src_vname"))
end

function _normalize_state_maps_input(state_maps, src::AbstractBayesNet,
                                     what::AbstractString)
    state_maps === nothing && return Dict{Symbol,Any}()
    out = Dict{Symbol,Any}()
    for entry in state_maps
        entry isa Pair ||
            throw(ArgumentError("$what: state_maps entries must be `var_name => state_map`, got $(repr(entry))"))
        k = entry.first
        k isa Symbol ||
            throw(ArgumentError("$what: state_maps keys must be Symbols, got $(repr(k))"))
        has_variable(src, k) || throw(UnknownVariableError(k))
        out[k] = entry.second
    end
    return out
end

function _match_edge_component(src_edges::Vector{Int}, dst_candidates::Vector{Int},
                               src_pos_fn, dst_pos_fn, what::AbstractString,
                               desc::AbstractString)
    isempty(dst_candidates) &&
        throw(ArgumentError("$what: $desc has no matching edge in codomain"))
    length(dst_candidates) == 1 && return fill(only(dst_candidates), length(src_edges))
    sorted_dst = sort(dst_candidates; by=e -> (dst_pos_fn(e), e))
    sorted_src = sort(collect(eachindex(src_edges));
                      by=i -> (src_pos_fn(src_edges[i]), src_edges[i]))
    out = Vector{Int}(undef, length(src_edges))
    for (rank, idx) in enumerate(sorted_src)
        out[idx] = sorted_dst[min(rank, length(sorted_dst))]
    end
    return out
end

# Build the 4-sort components and symbol maps for a morphism `src -> dst` (shared with
# `CategoricalInfluenceDiagrams`).
function _build_bn_morphism_maps(src::AbstractBayesNet, dst::AbstractBayesNet;
                                 variable_map=nothing, state_maps=nothing,
                                 what::AbstractString="bayesnet_morphism")
    allunique(variable_names(src)) ||
        throw(ArgumentError("$what: domain network must have unique variable names"))
    allunique(variable_names(dst)) ||
        throw(ArgumentError("$what: codomain network must have unique variable names"))

    raw_vmap = _normalize_symbol_pairs(variable_map, "$what variable_map")
    for (k, v) in raw_vmap
        has_variable(src, k) || throw(UnknownVariableError(k))
        has_variable(dst, v) || throw(UnknownVariableError(v))
    end
    raw_smaps = _normalize_state_maps_input(state_maps, src, what)

    # 1. Variable
    nV = nparts(src, :Variable)
    v_comp = Vector{Int}(undef, nV)
    vmap_dict = Dict{Symbol,Symbol}()
    for v in 1:nV
        vname = variable_name(src, v)
        target_name = if haskey(raw_vmap, vname)
            raw_vmap[vname]
        elseif has_variable(dst, vname)
            vname
        else
            throw(ArgumentError("$what: variable :$vname is not in variable_map and absent from codomain"))
        end
        w = variable_id(dst, target_name)
        v_comp[v] = w
        vmap_dict[vname] = target_name
    end

    # 2. State
    nS = nparts(src, :State)
    s_comp = Vector{Int}(undef, nS)
    smaps_dict = Dict{Symbol,Dict{Symbol,Symbol}}()
    for v in 1:nV
        vname = variable_name(src, v)
        w = v_comp[v]
        wname = variable_name(dst, w)
        src_sids = state_ids(src, v)
        dst_sids = state_ids(dst, w)
        src_snames = Symbol[subpart(src, s, :state_name) for s in src_sids]
        dst_snames = Symbol[subpart(dst, t, :state_name) for t in dst_sids]
        allunique(src_snames) ||
            throw(ArgumentError("$what: domain variable :$vname has duplicate state names"))
        allunique(dst_snames) ||
            throw(ArgumentError("$what: codomain variable :$wname has duplicate state names"))
        sm = _normalize_state_map_entry(src_snames, dst_snames, vname, wname,
                                        get(raw_smaps, vname, nothing), what)
        smaps_dict[vname] = sm
        dst_by_name = Dict{Symbol,Int}(subpart(dst, t, :state_name) => t for t in dst_sids)
        for s in src_sids
            s_comp[s] = dst_by_name[sm[subpart(src, s, :state_name)]]
        end
    end

    # 3. Mechanism
    nM = nparts(src, :Mechanism)
    m_comp = Vector{Int}(undef, nM)
    for m in 1:nM
        tv = target(src, m)
        w = v_comp[tv]
        cands = collect(Int, incident(dst, w, :target))
        isempty(cands) &&
            throw(ArgumentError("$what: mechanism :$(mechanism_name(src, m)) targeting :$(variable_name(src, tv)) has no mechanism targeting :$(variable_name(dst, w)) in codomain"))
        if length(cands) == 1
            m_comp[m] = only(cands)
        else
            mname = mechanism_name(src, m)
            matched = filter(c -> mechanism_name(dst, c) == mname, cands)
            length(matched) == 1 ||
                throw(ArgumentError("$what: codomain variable :$(variable_name(dst, w)) has multiple mechanisms; cannot uniquely match :$mname"))
            m_comp[m] = only(matched)
        end
    end

    # 4. Input
    nI = nparts(src, :Input)
    i_comp = Vector{Int}(undef, nI)
    grouped_inputs = Dict{Tuple{Int,Int},Vector{Int}}()
    for e in 1:nI
        m = subpart(src, e, :input_mechanism)
        sv = subpart(src, e, :input_variable)
        push!(get!(grouped_inputs, (m, sv), Int[]), e)
    end
    for ((m, sv), es) in grouped_inputs
        tm = m_comp[m]
        tsv = v_comp[sv]
        cands = Int[e2
                    for e2 in incident(dst, tm, :input_mechanism)
                    if subpart(dst, e2, :input_variable) == tsv]
        desc = "input edge :$(variable_name(src, sv)) -> :$(variable_name(src, target(src, m))) " *
               "(mapped to :$(variable_name(dst, tsv)) -> :$(variable_name(dst, target(dst, tm))))"
        matched = _match_edge_component(es, cands, e -> subpart(src, e, :input_position),
                                        e -> subpart(dst, e, :input_position), what, desc)
        for (e, e2) in zip(es, matched)
            i_comp[e] = e2
        end
    end

    return v_comp, s_comp, m_comp, i_comp, vmap_dict, smaps_dict
end

function _bn_morphism_validation_error(dom_net::AbstractBayesNet,
                                       codom_net::AbstractBayesNet,
                                       structural_map::ACSetTransformation,
                                       variable_map::AbstractDict{Symbol,Symbol},
                                       state_maps::AbstractDict{Symbol,
                                                                <:AbstractDict{Symbol,
                                                                               Symbol}};
                                       check_dom_codom::Bool=true)
    if check_dom_codom
        dom(structural_map) == unlabel_bayesnet(dom_net) ||
            return "dom(structural_map) does not match unlabel_bayesnet(dom_net)"
        codom(structural_map) == unlabel_bayesnet(codom_net) ||
            return "codom(structural_map) does not match unlabel_bayesnet(codom_net)"
    end
    is_natural(structural_map) || return "structural_map is not a natural transformation"

    v_comp = _comp_vec(structural_map, :Variable)
    s_comp = _comp_vec(structural_map, :State)
    dom_vnames = variable_names(dom_net)
    allunique(dom_vnames) || return "dom_net must have unique variable names"
    Set(keys(variable_map)) == Set(dom_vnames) ||
        return "variable_map keys do not match domain variables"
    Set(keys(state_maps)) == Set(dom_vnames) ||
        return "state_maps keys do not match domain variables"

    nV_cod = nparts(codom_net, :Variable)
    nS_cod = nparts(codom_net, :State)
    for v in parts(dom_net, :Variable)
        vname = variable_name(dom_net, v)
        w = v_comp[v]
        (1 <= w <= nV_cod) || return "variable component out of range for :$vname"
        wname = variable_name(codom_net, w)
        variable_map[vname] == wname ||
            return "variable_map[:$vname] = :$(variable_map[vname]) disagrees with structural_map (:$(wname))"

        sm = state_maps[vname]
        sids = state_ids(dom_net, v)
        snames = Symbol[subpart(dom_net, s, :state_name) for s in sids]
        allunique(snames) || return "dom_net variable :$vname has duplicate state names"
        Set(keys(sm)) == Set(snames) ||
            return "state_maps[:$vname] keys do not match states of :$vname"
        for s in sids
            sname = subpart(dom_net, s, :state_name)
            t = s_comp[s]
            (1 <= t <= nS_cod) || return "state component out of range for :$vname.:$sname"
            subpart(codom_net, t, :state_variable) == w ||
                return "state :$vname.:$sname maps to a state not belonging to :$wname"
            tname = subpart(codom_net, t, :state_name)
            sm[sname] == tname ||
                return "state_maps[:$vname][:$sname] = :$(sm[sname]) disagrees with structural_map (:$tname)"
        end
    end
    return nothing
end

# BayesNetMorphism
##################

"""
    BayesNetMorphism(dom_net, codom_net, structural_map, variable_map, state_maps)

A structure-preserving morphism `dom_net → codom_net` between two `BayesNet`s, wrapping:

- `dom_net::BayesNet` and `codom_net::BayesNet`: domain and codomain networks;
- `structural_map::ACSetTransformation`: a natural transformation on the unlabelled
  4-sort structural schema [`SchBayesNetStruct`](@ref) (`Variable`, `State`, `Mechanism`,
  `Input`), validated with `is_natural(structural_map)` at construction;
- `variable_map::Dict{Symbol,Symbol}`: mapping each domain variable name to its codomain
  variable name;
- `state_maps::Dict{Symbol,Dict{Symbol,Symbol}}`: mapping each domain variable's states
  to states of its image variable (supporting bijections/renamings and surjective state
  coarsenings `S_X ↠ S_Y`).

Construct morphisms ergonomically with [`bayesnet_morphism`](@ref) and [`id_morphism`](@ref),
compose them with [`compose_morphisms`](@ref) (or `compose`), test coarsenings with
[`is_state_coarsening`](@ref), and push stochastic kernels and models forward with
[`pushforward_kernels`](@ref) and [`pushforward`](@ref).
"""
struct BayesNetMorphism{T<:ACSetTransformation}
    dom_net::BayesNet
    codom_net::BayesNet
    structural_map::T
    variable_map::Dict{Symbol,Symbol}
    state_maps::Dict{Symbol,Dict{Symbol,Symbol}}
    function BayesNetMorphism(dom_net::BayesNet, codom_net::BayesNet, structural_map::T,
                              variable_map::AbstractDict{Symbol,Symbol},
                              state_maps::AbstractDict{Symbol,
                                                       <:AbstractDict{Symbol,Symbol}}) where {T<:ACSetTransformation}
        vmap = Dict{Symbol,Symbol}(variable_map)
        smaps = Dict{Symbol,Dict{Symbol,Symbol}}(k => Dict{Symbol,Symbol}(v)
                                                 for (k, v) in state_maps)
        err = _bn_morphism_validation_error(dom_net, codom_net, structural_map, vmap, smaps)
        err === nothing || throw(ArgumentError("BayesNetMorphism: $err"))
        return new{T}(dom_net, codom_net, structural_map, vmap, smaps)
    end
end

dom(m::BayesNetMorphism) = m.dom_net
codom(m::BayesNetMorphism) = m.codom_net

function Base.:(==)(a::BayesNetMorphism, b::BayesNetMorphism)
    return a.dom_net == b.dom_net && a.codom_net == b.codom_net &&
           _struct_components(a.structural_map, _BN_STRUCT_OBS) ==
           _struct_components(b.structural_map, _BN_STRUCT_OBS) &&
           a.variable_map == b.variable_map && a.state_maps == b.state_maps
end

function Base.hash(m::BayesNetMorphism, h::UInt)
    return hash(m.state_maps,
                hash(m.variable_map,
                     hash(_struct_components(m.structural_map, _BN_STRUCT_OBS),
                          hash(m.codom_net, hash(m.dom_net, hash(:BayesNetMorphism, h))))))
end

function Base.show(io::IO, m::BayesNetMorphism)
    return print(io, "BayesNetMorphism(", nparts(m.dom_net, :Variable), " vars, ",
                 nparts(m.dom_net, :State), " states -> ", nparts(m.codom_net, :Variable),
                 " vars, ", nparts(m.codom_net, :State), " states)")
end

"""
    bayesnet_morphism(src::BayesNet, dst::BayesNet; variable_map = nothing,
                      state_maps = nothing) -> BayesNetMorphism

Build and validate a [`BayesNetMorphism`](@ref) `src → dst` across all four sorts
(`Variable`, `State`, `Mechanism`, `Input`) of [`SchBayesNetStruct`](@ref).

- `variable_map` maps domain variable names to codomain variable names (a `Dict` or vector
  of `Pair{Symbol,Symbol}`); omitted variables default to the codomain variable with the
  same name.
- `state_maps` maps domain variable names to state mappings (each a `Dict{Symbol,Symbol}`,
  vector of `Pair{Symbol,Symbol}`, or `Symbol -> Symbol` function); omitted variables
  default to identity matching by state name.

Supports exact renamings, subnetwork embeddings, variable quotients, and surjective state
coarsenings `S_X ↠ S_Y`. Throws `ArgumentError`, `UnknownVariableError`, or
`UnknownStateError` if no natural transformation exists for the supplied maps.
"""
function bayesnet_morphism(src::BayesNet, dst::BayesNet; variable_map=nothing,
                           state_maps=nothing)
    v_comp, s_comp, m_comp, i_comp, vmap_dict, smaps_dict = _build_bn_morphism_maps(src,
                                                                                    dst;
                                                                                    variable_map=variable_map,
                                                                                    state_maps=state_maps,
                                                                                    what="bayesnet_morphism")
    f = ACSetTransformation((Variable=v_comp, State=s_comp, Mechanism=m_comp, Input=i_comp),
                            unlabel_bayesnet(src), unlabel_bayesnet(dst))
    return BayesNetMorphism(src, dst, f, vmap_dict, smaps_dict)
end

"""
    id_morphism(bn::BayesNet) -> BayesNetMorphism

The identity [`BayesNetMorphism`](@ref) `bn → bn`, acting as the identity on all four
sorts (`Variable`, `State`, `Mechanism`, `Input`).
"""
function id_morphism(bn::BayesNet)
    s = unlabel_bayesnet(bn)
    f = ACSetTransformation((Variable=collect(1:nparts(bn, :Variable)),
                             State=collect(1:nparts(bn, :State)),
                             Mechanism=collect(1:nparts(bn, :Mechanism)),
                             Input=collect(1:nparts(bn, :Input))), s, s)
    vmap = Dict{Symbol,Symbol}(variable_name(bn, v) => variable_name(bn, v)
                               for v in parts(bn, :Variable))
    smaps = Dict{Symbol,Dict{Symbol,Symbol}}(variable_name(bn, v) => Dict{Symbol,Symbol}(st => st
                                                                                         for st in
                                                                                             states(bn,
                                                                                                    v))
                                             for v in parts(bn, :Variable))
    return BayesNetMorphism(bn, bn, f, vmap, smaps)
end

"""
    compose_morphisms(f::BayesNetMorphism, g::BayesNetMorphism) -> BayesNetMorphism

Compose two [`BayesNetMorphism`](@ref)s `f : A → B` and `g : B → C` in diagrammatic order
(`f` then `g`), verifying `f.codom_net == g.dom_net`, composing their structural
`ACSetTransformation`s in `infer_acset_cat`, and composing their `variable_map` and
`state_maps`. Satisfies associativity and left/right unit laws with [`id_morphism`](@ref).
"""
function compose_morphisms(f::BayesNetMorphism, g::BayesNetMorphism)
    f.codom_net == g.dom_net ||
        throw(ArgumentError("compose_morphisms: codomain of first morphism does not equal domain of second morphism"))
    cat = infer_acset_cat(dom(f.structural_map))
    comp_map = force(compose[cat](f.structural_map, g.structural_map))
    vmap = Dict{Symbol,Symbol}(k => g.variable_map[v] for (k, v) in f.variable_map)
    smaps = Dict{Symbol,Dict{Symbol,Symbol}}(vname => Dict{Symbol,Symbol}(st => g.state_maps[f.variable_map[vname]][t]
                                                                          for (st, t) in sm)
                                             for (vname, sm) in f.state_maps)
    return BayesNetMorphism(f.dom_net, g.codom_net, comp_map, vmap, smaps)
end

compose(f::BayesNetMorphism, g::BayesNetMorphism) = compose_morphisms(f, g)
function compose(f::BayesNetMorphism, g::BayesNetMorphism, hs::BayesNetMorphism...)
    return foldl(compose_morphisms, hs; init=compose_morphisms(f, g))
end

"""
    is_valid_morphism(m::BayesNetMorphism) -> Bool

Whether `m.structural_map` is a natural transformation from `unlabel_bayesnet(m.dom_net)`
to `unlabel_bayesnet(m.codom_net)` and agrees with `m.variable_map` and `m.state_maps`.
"""
function is_valid_morphism(m::BayesNetMorphism)
    return _bn_morphism_validation_error(m.dom_net, m.codom_net, m.structural_map,
                                         m.variable_map, m.state_maps) === nothing
end

"""
    is_state_coarsening(m::BayesNetMorphism) -> Bool

Whether `m` is a genuine state coarsening: valid, bijective on `Variable`, surjective on
`State` for every variable, and strictly non-injective on the states of at least one
variable.
"""
function is_state_coarsening(m::BayesNetMorphism)
    is_valid_morphism(m) || return false
    return _is_state_coarsening_parts(m.dom_net, m.codom_net, m.structural_map)
end

function _is_state_coarsening_parts(dom_net::AbstractBayesNet, codom_net::AbstractBayesNet,
                                    structural_map::ACSetTransformation)
    nV_dom = nparts(dom_net, :Variable)
    nV_cod = nparts(codom_net, :Variable)
    nV_dom == nV_cod || return false
    v_comp = _comp_vec(structural_map, :Variable)
    allunique(v_comp) || return false
    s_comp = _comp_vec(structural_map, :State)
    nS_dom = nparts(dom_net, :State)
    nS_cod = nparts(codom_net, :State)
    length(unique(s_comp)) == nS_cod || return false
    return nS_dom > nS_cod
end

# Fiber weights and functorial kernel pushforward
#################################################

function _variable_raw_weights(src_bn::AbstractBayesNet, v::Int, vname::Symbol,
                               src_sids::Vector{Int}, weights)
    weights === nothing && return nothing
    if !(weights isa AbstractDict)
        throw(ArgumentError("pushforward: weights must be an AbstractDict keyed by source variable name, got $(typeof(weights))"))
    end
    haskey(weights, vname) || return nothing
    entry = weights[vname]
    n = length(src_sids)
    if entry isa FiniteKernel
        isempty(entry.dom) && length(factors(entry.codom)) == 1 &&
            only(factors(entry.codom)) == axis(src_bn, v) ||
            throw(ArgumentError("pushforward: kernel weight for :$vname must be a marginal distribution I -> :$vname matching its states"))
        return collect(vec(entry.table))
    elseif entry isa AbstractVector{<:Real}
        length(entry) == n ||
            throw(ArgumentError("pushforward: weight vector for :$vname has length $(length(entry)), expected $n"))
        all(x -> isfinite(x) && x >= 0, entry) ||
            throw(ArgumentError("pushforward: weights for :$vname must be finite and nonnegative"))
        return collect(entry)
    elseif entry isa AbstractDict
        raw = Real[]
        for s in src_sids
            sname = subpart(src_bn, s, :state_name)
            haskey(entry, sname) ||
                throw(ArgumentError("pushforward: weights[:$vname] omits state :$sname"))
            w = entry[sname]
            (w isa Real && isfinite(w) && w >= 0) ||
                throw(ArgumentError("pushforward: weight for :$vname.:$sname must be finite and nonnegative, got $(repr(w))"))
            push!(raw, w)
        end
        return raw
    end
    throw(ArgumentError("pushforward: unsupported weight entry type $(typeof(entry)) for :$vname"))
end

# For source variable `v` mapped to codomain variable `w`, return `(fibers, fiber_ws)`
# where `fibers[j]` lists source state indices (in `state_position` order) mapping to
# codomain state index `j`, and `fiber_ws[j]` are normalized weights summing to 1 over
# `fibers[j]`. Shared with `CategoricalInfluenceDiagrams`.
function _fiber_weights(src_bn::AbstractBayesNet, v::Int, dst_bn::AbstractBayesNet, w::Int,
                        s_comp::Vector{Int}, weights)
    vname = variable_name(src_bn, v)
    wname = variable_name(dst_bn, w)
    src_sids = state_ids(src_bn, v)
    dst_sids = state_ids(dst_bn, w)
    dst_pos = Dict{Int,Int}(sid => j for (j, sid) in enumerate(dst_sids))
    fibers = [Int[] for _ in eachindex(dst_sids)]
    for (i, sid) in enumerate(src_sids)
        t = s_comp[sid]
        haskey(dst_pos, t) ||
            throw(ArgumentError("pushforward: state :$(subpart(src_bn, sid, :state_name)) of :$vname does not map to a state of :$wname"))
        push!(fibers[dst_pos[t]], i)
    end
    for (j, fib) in enumerate(fibers)
        isempty(fib) &&
            throw(ArgumentError("pushforward: codomain state :$(subpart(dst_bn, dst_sids[j], :state_name)) of :$wname has an empty fiber in :$vname"))
    end
    raw = _variable_raw_weights(src_bn, v, vname, src_sids, weights)
    if raw === nothing
        ws = [fill(1 // length(fib), length(fib)) for fib in fibers]
        return fibers, ws
    end
    exact = all(x -> x isa Union{Integer,Rational}, raw)
    if exact
        ws_r = Vector{Vector{Rational{BigInt}}}(undef, length(fibers))
        for (j, fib) in enumerate(fibers)
            vals = Rational{BigInt}[Rational{BigInt}(raw[i]) for i in fib]
            tot = sum(vals)
            tot > 0 ||
                throw(ArgumentError("pushforward: fiber over :$wname.:$(subpart(dst_bn, dst_sids[j], :state_name)) has zero total weight"))
            ws_r[j] = [x // tot for x in vals]
        end
        return fibers, ws_r
    end
    ws_f = Vector{Vector{Float64}}(undef, length(fibers))
    for (j, fib) in enumerate(fibers)
        vals = Float64[Float64(raw[i]) for i in fib]
        tot = sum(vals)
        tot > 0 ||
            throw(ArgumentError("pushforward: fiber over :$wname.:$(subpart(dst_bn, dst_sids[j], :state_name)) has zero total weight"))
        ws_f[j] = vals ./ tot
    end
    return fibers, ws_f
end

function _child_state_index_map(src_bn::AbstractBayesNet, v::Int, dst_bn::AbstractBayesNet,
                                w::Int, s_comp::Vector{Int})
    src_sids = state_ids(src_bn, v)
    dst_sids = state_ids(dst_bn, w)
    dst_pos = Dict{Int,Int}(sid => j for (j, sid) in enumerate(dst_sids))
    return Int[dst_pos[s_comp[sid]] for sid in src_sids]
end

function _lookup_src_kernel(src_bn::AbstractBayesNet, mech::Int, kernels::AbstractDict)
    vname = variable_name(src_bn, target(src_bn, mech))
    if kernels isa AbstractDict{Symbol}
        haskey(kernels, vname) && return kernels[vname]
        throw(MissingKernelError(vname, kernel_ref(src_bn, mech)))
    elseif kernels isa AbstractDict{<:KernelRef}
        k = resolve_kernel(src_bn, mech, kernels)
        k === nothing && throw(MissingKernelError(vname, kernel_ref(src_bn, mech)))
        return k
    end
    if haskey(kernels, vname)
        return kernels[vname]
    end
    ref = kernel_ref(src_bn, mech)
    ref isa KernelRef && !(ref isa NoRef) && haskey(kernels, ref) && return kernels[ref]
    throw(MissingKernelError(vname, ref isa KernelRef ? ref : NoRef()))
end

# Match each codomain input slot of `mech_dst` to its unique source input slot of `mech_src`
# via `i_comp`. Returns `src_slot_for_dst_slot::Vector{Int}` (length `length(dst_eids)`).
function _parent_slot_bijection(src_bn::AbstractBayesNet, mech_src::Int,
                                dst_bn::AbstractBayesNet, mech_dst::Int,
                                i_comp::Vector{Int})
    src_eids = input_ids(src_bn, mech_src)
    dst_eids = input_ids(dst_bn, mech_dst)
    length(src_eids) == length(dst_eids) ||
        throw(ArgumentError("pushforward_kernels: mechanism :$(mechanism_name(src_bn, mech_src)) has $(length(src_eids)) inputs but its codomain mechanism :$(mechanism_name(dst_bn, mech_dst)) has $(length(dst_eids))"))
    mapped = Int[i_comp[e] for e in src_eids]
    allunique(mapped) ||
        throw(ArgumentError("pushforward_kernels: morphism merges distinct parents of mechanism :$(mechanism_name(src_bn, mech_src))"))
    src_by_dst = Dict{Int,Int}(mapped[i] => i for i in eachindex(src_eids))
    perm = Vector{Int}(undef, length(dst_eids))
    for (j, e2) in enumerate(dst_eids)
        haskey(src_by_dst, e2) ||
            throw(ArgumentError("pushforward_kernels: codomain input edge $e2 of :$(mechanism_name(dst_bn, mech_dst)) has no preimage in :$(mechanism_name(src_bn, mech_src))"))
        perm[j] = src_by_dst[e2]
    end
    return perm
end

# Push forward all mechanism kernels of `src_bn` along `structural_map` to `dst_bn` (shared
# with `CategoricalInfluenceDiagrams`).
function _pushforward_bn_kernels(src_bn::AbstractBayesNet, dst_bn::AbstractBayesNet,
                                 structural_map::ACSetTransformation,
                                 kernels::AbstractDict; weights=nothing,
                                 atol::Real=DEFAULT_ATOL)
    v_comp = _comp_vec(structural_map, :Variable)
    s_comp = _comp_vec(structural_map, :State)
    m_comp = _comp_vec(structural_map, :Mechanism)
    i_comp = _comp_vec(structural_map, :Input)

    seen_dst_mech = Set{Int}()
    out = Dict{Symbol,FiniteKernel}()

    for mech_src in mechanisms(src_bn)
        mech_dst = m_comp[mech_src]
        mech_dst in seen_dst_mech &&
            throw(ArgumentError("pushforward_kernels: multiple source mechanisms map to codomain mechanism :$(mechanism_name(dst_bn, mech_dst))"))
        push!(seen_dst_mech, mech_dst)

        v = target(src_bn, mech_src)
        w = target(dst_bn, mech_dst)
        vname = variable_name(src_bn, v)
        wname = variable_name(dst_bn, w)

        K_src = _lookup_src_kernel(src_bn, mech_src, kernels)
        src_pids = inputs(src_bn, mech_src)
        dst_pids = inputs(dst_bn, mech_dst)
        expected_dom = FiniteSpace(FiniteAxis[axis(src_bn, p) for p in src_pids])
        expected_codom = syntax_space(src_bn, v)
        K_src.dom == expected_dom ||
            throw(KernelBindingError(vname, :dom, expected_dom, K_src.dom))
        K_src.codom == expected_codom ||
            throw(KernelBindingError(vname, :codom, expected_codom, K_src.codom))

        # `src_for_dst[j]` is the position in `src_pids` corresponding to `dst_pids[j]`.
        src_for_dst = _parent_slot_bijection(src_bn, mech_src, dst_bn, mech_dst, i_comp)
        dst_for_src = invperm(src_for_dst)
        child_map = _child_state_index_map(src_bn, v, dst_bn, w, s_comp)

        r = length(dst_pids)
        fibers_list = Vector{Vector{Vector{Int}}}(undef, r)
        ws_list = Vector{Vector{Vector}}(undef, r)
        all_rational_w = true
        for j in 1:r
            fibs, fws = _fiber_weights(src_bn, src_pids[src_for_dst[j]], dst_bn,
                                       dst_pids[j], s_comp, weights)
            fibers_list[j] = fibs
            ws_list[j] = fws
            all_rational_w &= all(fw -> eltype(fw) <: Rational, fws)
        end

        T_el = (eltype(K_src.table) <: Rational && all_rational_w) ?
               promote_type(eltype(K_src.table), Rational{BigInt}) : Float64
        n_src_out = nstates(src_bn, v)
        n_dst_out = nstates(dst_bn, w)
        dst_pdims = Tuple(nstates(dst_bn, p) for p in dst_pids)
        table = zeros(T_el, (n_dst_out, dst_pdims...))

        if r == 0
            for i_src in 1:n_src_out
                table[child_map[i_src]] += convert(T_el, K_src.table[i_src])
            end
        else
            for ci_dst in CartesianIndices(dst_pdims)
                choice_ranges = ntuple(j -> 1:length(fibers_list[j][ci_dst[j]]), r)
                for ch in CartesianIndices(choice_ranges)
                    wt = one(T_el)
                    for j in 1:r
                        wt *= convert(T_el, ws_list[j][ci_dst[j]][ch[j]])
                    end
                    iszero(wt) && continue
                    fine_src_idx = ntuple(i -> fibers_list[dst_for_src[i]][ci_dst[dst_for_src[i]]][ch[dst_for_src[i]]],
                                          r)
                    @inbounds for i_src in 1:n_src_out
                        table[child_map[i_src], ci_dst] += wt * convert(T_el,
                                                                        K_src.table[i_src,
                                                                                    fine_src_idx...])
                    end
                end
            end
        end

        dst_dom = FiniteSpace(FiniteAxis[axis(dst_bn, p) for p in dst_pids])
        dst_codom = syntax_space(dst_bn, w)
        out[wname] = FiniteKernel(dst_dom, dst_codom, table; atol=atol, name=wname)
    end
    return out
end

function _check_model_matches_dom(m::BayesNetMorphism, model::BayesModel)
    bn = syntax(model)
    unlabel_bayesnet(bn) == dom(m.structural_map) ||
        throw(ArgumentError("pushforward: model syntax structure does not match morphism domain"))
    variable_names(bn) == variable_names(m.dom_net) ||
        throw(ArgumentError("pushforward: model variable names do not match morphism domain"))
    for v in parts(bn, :Variable)
        states(bn, v) == states(m.dom_net, v) ||
            throw(ArgumentError("pushforward: states of :$(variable_name(bn, v)) do not match morphism domain"))
    end
    return nothing
end

"""
    pushforward_kernels(m::BayesNetMorphism, kernels::AbstractDict;
                        weights = nothing, atol = DEFAULT_ATOL) -> Dict{Symbol,FiniteKernel}
    pushforward_kernels(m::BayesNetMorphism, model::BayesModel;
                        weights = nothing, atol = DEFAULT_ATOL) -> Dict{Symbol,FiniteKernel}

Push conditional probability kernels on `m.dom_net` forward along the
[`BayesNetMorphism`](@ref) `m : src → dst`, returning a dictionary of normalized
`FiniteKernel`s keyed by codomain variable name.

For each mechanism `P_1 ⊗ ... ⊗ P_r → X` mapped to `Q_1 ⊗ ... ⊗ Q_r → Y`, fine child
probabilities are summed over each coarse child fiber `π_X⁻¹(y)`, and fine parent
assignments in each coarse parent fiber `π_{P_j}⁻¹(c_j)` are averaged according to
`weights` (uniform within each fiber by default, or supplied per source variable as a
state-to-weight `Dict`, state-ordered vector, or marginal `FiniteKernel` `I → P_j`).

When `kernels` are exactly lumpable with respect to `m` (see [`is_lumpable`](@ref)), the
result is independent of `weights` and satisfies exact functoriality
`pushforward_kernels(compose_morphisms(f, g), K) ≈ pushforward_kernels(g, pushforward_kernels(f, K))`.
"""
function pushforward_kernels(m::BayesNetMorphism, kernels::AbstractDict; weights=nothing,
                             atol::Real=DEFAULT_ATOL)
    is_valid_morphism(m) ||
        throw(ArgumentError("pushforward_kernels: morphism is not valid"))
    return _pushforward_bn_kernels(m.dom_net, m.codom_net, m.structural_map, kernels;
                                   weights=weights, atol=atol)
end

function pushforward_kernels(m::BayesNetMorphism, model::BayesModel; weights=nothing,
                             atol::Real=DEFAULT_ATOL)
    is_valid_morphism(m) ||
        throw(ArgumentError("pushforward_kernels: morphism is not valid"))
    _check_model_matches_dom(m, model)
    return _pushforward_bn_kernels(syntax(model), m.codom_net, m.structural_map,
                                   _extract_model_kernels(model); weights=weights,
                                   atol=atol)
end

"""
    is_lumpable(m::BayesNetMorphism, kernels::AbstractDict; atol = DEFAULT_ATOL) -> Bool
    is_lumpable(m::BayesNetMorphism, model::BayesModel; atol = DEFAULT_ATOL) -> Bool

Whether `kernels` (or `model`) are exactly lumpable with respect to `m`: for every
mechanism `P_1 ⊗ ... ⊗ P_r → X` and every coarse parent state tuple `c`, all fine parent
states in the fiber `π_P⁻¹(c)` induce the exact same pushed-forward distribution over the
coarse states of `m(X)` (within `atol`).

Exact lumpability guarantees that [`pushforward_kernels`](@ref) is independent of fiber
`weights`, composes strictly functorially (`pushforward_kernels(g ∘ f, K) ≈
pushforward_kernels(g, pushforward_kernels(f, K))`), and preserves joint and marginal
distributions under [`pushforward`](@ref).
"""
function is_lumpable(m::BayesNetMorphism, kernels::AbstractDict; atol::Real=DEFAULT_ATOL)
    is_valid_morphism(m) || return false
    src_bn, dst_bn = m.dom_net, m.codom_net
    s_comp = _comp_vec(m.structural_map, :State)
    m_comp = _comp_vec(m.structural_map, :Mechanism)
    i_comp = _comp_vec(m.structural_map, :Input)
    return _is_lumpable_bn(src_bn, dst_bn, s_comp, m_comp, i_comp, kernels; atol=atol)
end

function is_lumpable(m::BayesNetMorphism, model::BayesModel; atol::Real=DEFAULT_ATOL)
    is_valid_morphism(m) || return false
    _check_model_matches_dom(m, model)
    s_comp = _comp_vec(m.structural_map, :State)
    m_comp = _comp_vec(m.structural_map, :Mechanism)
    i_comp = _comp_vec(m.structural_map, :Input)
    return _is_lumpable_bn(syntax(model), m.codom_net, s_comp, m_comp, i_comp,
                           _extract_model_kernels(model); atol=atol)
end

function _is_lumpable_bn(src_bn::AbstractBayesNet, dst_bn::AbstractBayesNet,
                         s_comp::Vector{Int}, m_comp::Vector{Int}, i_comp::Vector{Int},
                         kernels::AbstractDict; atol::Real=DEFAULT_ATOL)
    for mech_src in mechanisms(src_bn)
        mech_dst = m_comp[mech_src]
        v = target(src_bn, mech_src)
        w = target(dst_bn, mech_dst)
        src_pids = inputs(src_bn, mech_src)
        dst_pids = inputs(dst_bn, mech_dst)
        length(src_pids) == length(dst_pids) || return false
        src_eids = input_ids(src_bn, mech_src)
        dst_eids = input_ids(dst_bn, mech_dst)
        mapped = Int[i_comp[e] for e in src_eids]
        (allunique(mapped) && Set(mapped) == Set(dst_eids)) || return false
        src_by_dst = Dict{Int,Int}(mapped[i] => i for i in eachindex(src_eids))
        src_for_dst = Int[src_by_dst[e2] for e2 in dst_eids]
        dst_for_src = invperm(src_for_dst)

        r = length(dst_pids)
        r == 0 && continue
        K_src = _lookup_src_kernel(src_bn, mech_src, kernels)
        child_map = _child_state_index_map(src_bn, v, dst_bn, w, s_comp)
        n_src_out = nstates(src_bn, v)
        n_dst_out = nstates(dst_bn, w)

        fibers_list = Vector{Vector{Vector{Int}}}(undef, r)
        for j in 1:r
            fibs, _ = _fiber_weights(src_bn, src_pids[src_for_dst[j]], dst_bn,
                                     dst_pids[j], s_comp, nothing)
            fibers_list[j] = fibs
        end
        dst_pdims = Tuple(nstates(dst_bn, p) for p in dst_pids)
        for ci_dst in CartesianIndices(dst_pdims)
            choice_ranges = ntuple(j -> 1:length(fibers_list[j][ci_dst[j]]), r)
            ref_q = nothing
            for ch in CartesianIndices(choice_ranges)
                fine_src_idx = ntuple(i -> fibers_list[dst_for_src[i]][ci_dst[dst_for_src[i]]][ch[dst_for_src[i]]],
                                      r)
                q = zeros(Float64, n_dst_out)
                for i_src in 1:n_src_out
                    q[child_map[i_src]] += Float64(K_src.table[i_src, fine_src_idx...])
                end
                if ref_q === nothing
                    ref_q = q
                elseif !isapprox(q, ref_q; atol=atol)
                    return false
                end
            end
        end
    end
    return true
end

"""
    pushforward(m::BayesNetMorphism, model::BayesModel; weights = nothing, note = "",
                atol = DEFAULT_ATOL) -> BayesModel
    pushforward(m::BayesNetMorphism, k::FiniteKernel; weights = nothing,
                atol = DEFAULT_ATOL) -> FiniteKernel

Push a `BayesModel` or `FiniteKernel` (including joint and marginal distributions
`I → X_1 ⊗ ... ⊗ X_k`) forward along a [`BayesNetMorphism`](@ref) `m : src → dst`.

- On a `BayesModel`, binds all pushed-forward kernels from [`pushforward_kernels`](@ref)
  onto `m.codom_net`, pushes any recorded hard `evidence` forward along `m.variable_map`
  and `m.state_maps`, and appends a `:pushforward` `ModelEvent` to `history`.
- On a `FiniteKernel` `k`, sums probabilities over codomain state fibers and averages over
  domain state fibers according to `weights` (for a state distribution `I → ⊗ X_i`, the
  domain is empty and the pushforward is purely deterministic marginalisation over fibers).
"""
function pushforward(m::BayesNetMorphism, k::FiniteKernel; weights=nothing,
                     atol::Real=DEFAULT_ATOL)
    is_valid_morphism(m) || throw(ArgumentError("pushforward: morphism is not valid"))
    src_bn, dst_bn = m.dom_net, m.codom_net
    v_comp = _comp_vec(m.structural_map, :Variable)
    s_comp = _comp_vec(m.structural_map, :State)

    dom_axes = factors(k.dom)
    codom_axes = factors(k.codom)
    n_in = length(dom_axes)
    n_out = length(codom_axes)

    dst_dom_axes = Vector{FiniteAxis}(undef, n_in)
    fibers_in = Vector{Vector{Vector{Int}}}(undef, n_in)
    ws_in = Vector{Vector{Vector}}(undef, n_in)
    all_rational_w = true
    for j in 1:n_in
        a = dom_axes[j]
        has_variable(src_bn, a.name) || throw(UnknownVariableError(a.name))
        v = variable_id(src_bn, a.name)
        a == axis(src_bn, v) ||
            throw(ArgumentError("pushforward: domain axis $(a) does not match variable :$(a.name) in morphism domain"))
        w = v_comp[v]
        dst_dom_axes[j] = axis(dst_bn, w)
        fibs, fws = _fiber_weights(src_bn, v, dst_bn, w, s_comp, weights)
        fibers_in[j] = fibs
        ws_in[j] = fws
        all_rational_w &= all(fw -> eltype(fw) <: Rational, fws)
    end

    dst_codom_axes = Vector{FiniteAxis}(undef, n_out)
    out_maps = Vector{Vector{Int}}(undef, n_out)
    for i in 1:n_out
        b = codom_axes[i]
        has_variable(src_bn, b.name) || throw(UnknownVariableError(b.name))
        v = variable_id(src_bn, b.name)
        b == axis(src_bn, v) ||
            throw(ArgumentError("pushforward: codomain axis $(b) does not match variable :$(b.name) in morphism domain"))
        w = v_comp[v]
        dst_codom_axes[i] = axis(dst_bn, w)
        out_maps[i] = _child_state_index_map(src_bn, v, dst_bn, w, s_comp)
    end

    dst_dom = FiniteSpace(dst_dom_axes)
    dst_codom = FiniteSpace(dst_codom_axes)
    T_el = (eltype(k.table) <: Rational && all_rational_w) ?
           promote_type(eltype(k.table), Rational{BigInt}) : Float64
    table = zeros(T_el, (size(dst_codom)..., size(dst_dom)...))

    src_out_dims = size(k.codom)
    dst_in_dims = size(dst_dom)

    if n_in == 0
        for ci_out in CartesianIndices(src_out_dims)
            mapped_out = ntuple(i -> out_maps[i][ci_out[i]], n_out)
            table[mapped_out...] += convert(T_el, k.table[ci_out])
        end
    else
        for ci_in in CartesianIndices(dst_in_dims)
            choice_ranges = ntuple(j -> 1:length(fibers_in[j][ci_in[j]]), n_in)
            for ch in CartesianIndices(choice_ranges)
                wt = one(T_el)
                for j in 1:n_in
                    wt *= convert(T_el, ws_in[j][ci_in[j]][ch[j]])
                end
                iszero(wt) && continue
                fine_in = ntuple(j -> fibers_in[j][ci_in[j]][ch[j]], n_in)
                for ci_out in CartesianIndices(src_out_dims)
                    mapped_out = ntuple(i -> out_maps[i][ci_out[i]], n_out)
                    table[mapped_out..., ci_in] += wt * convert(T_el,
                                                                k.table[ci_out, fine_in...])
                end
            end
        end
    end

    return FiniteKernel(dst_dom, dst_codom, table; atol=atol)
end

function pushforward(m::BayesNetMorphism, model::BayesModel; weights=nothing,
                     note::AbstractString="", atol::Real=DEFAULT_ATOL)
    is_valid_morphism(m) || throw(ArgumentError("pushforward: morphism is not valid"))
    _check_model_matches_dom(m, model)

    dst_bn = deepcopy(m.codom_net)
    dst_model = BayesModel(dst_bn)

    base_ks = _extract_model_kernels(model)
    if !isempty(base_ks) && has_semantics(model)
        pushed = _pushforward_bn_kernels(syntax(model), dst_bn, m.structural_map, base_ks;
                                         weights=weights, atol=atol)
        for mech in mechanisms(dst_bn)
            wname = variable_name(dst_bn, target(dst_bn, mech))
            haskey(pushed, wname) || continue
            dst_model = bind_kernel(dst_model, wname => pushed[wname]; atol=atol)
        end
    end

    if !isempty(evidence(model))
        ev_map = Dict{Symbol,Symbol}()
        for (x, s) in evidence(model)
            y = m.variable_map[x]
            t = m.state_maps[x][s]
            haskey(ev_map, y) && ev_map[y] != t &&
                throw(ArgumentError("pushforward: conflicting pushed-forward evidence on :$y (:$t vs :$(ev_map[y]))"))
            ev_map[y] = t
        end
        ev_pairs = sort!(collect(Pair{Symbol,Symbol}, ev_map); by=first)
        isempty(ev_pairs) || (dst_model = observe(dst_model, ev_pairs))
    end

    default_note = "pushed forward along BayesNetMorphism (" *
                   "variables=$(nparts(dst_bn, :Variable)), " *
                   "states=$(nparts(dst_bn, :State)))"
    ev_note = isempty(note) ? default_note : String(note)
    ev = ModelEvent(:pushforward, :network, nothing, nothing; note=ev_note)
    dst_model = _with(dst_model; history=vcat(history(model), [ev]))
    all_bound = has_semantics(model) &&
                all(mech -> haskey(kernels(dst_model),
                                   kernel_ref(syntax(dst_model), mech)),
                    mechanisms(syntax(dst_model)))
    validate(dst_model; closed=isempty(exogenous(syntax(dst_model))), semantics=all_bound,
             atol=atol)
    return dst_model
end
