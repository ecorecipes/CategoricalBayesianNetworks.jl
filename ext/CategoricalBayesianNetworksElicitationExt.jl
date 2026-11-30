module CategoricalBayesianNetworksElicitationExt

using CategoricalBayesianNetworks
using CategoricalBayesianNetworks: BayesNet, BayesModel, Open, bayesnet, bind_cpt,
                                   categorical_joint, DEFAULT_ATOL
import ExpertElicitation as EE

function _build_elicited_bayesnet(ecpts::AbstractVector{<:EE.ElicitedCPT})
    isempty(ecpts) && throw(ArgumentError("expected at least one ElicitedCPT"))
    var_states = Dict{Symbol,Vector{Symbol}}()
    child_set = Set{Symbol}()
    parent_map = Dict{Symbol,Vector{Symbol}}()
    for ecpt in ecpts
        c = ecpt.child_name
        c in child_set && throw(ArgumentError("duplicate elicited CPT for variable :$c"))
        push!(child_set, c)
        if haskey(var_states, c)
            var_states[c] == ecpt.child_states ||
                throw(ArgumentError("inconsistent state labels for variable :$c"))
        else
            var_states[c] = copy(ecpt.child_states)
        end
        parent_map[c] = copy(ecpt.parent_names)
        for (p, ps) in zip(ecpt.parent_names, ecpt.parent_states)
            if haskey(var_states, p)
                var_states[p] == ps ||
                    throw(ArgumentError("inconsistent state labels for parent variable :$p"))
            else
                var_states[p] = copy(ps)
            end
        end
    end

    exogenous = [v for v in keys(var_states) if !(v in child_set)]
    sort!(exogenous)
    children_sorted = sort!(collect(child_set))
    vars = [v => var_states[v] for v in vcat(exogenous, children_sorted)]
    mechs = [c => parent_map[c] for c in children_sorted]
    bn = bayesnet(vars...; mechanisms=mechs, closed=false)
    return bn, exogenous, children_sorted
end

function CategoricalBayesianNetworks.Open(ecpts::AbstractVector{<:EE.ElicitedCPT};
                                          inputs::Union{Nothing,AbstractVector{Symbol}}=nothing,
                                          outputs::Union{Nothing,AbstractVector{Symbol}}=nothing,
                                          validate::Bool=true)
    bn, exogenous, children_sorted = _build_elicited_bayesnet(ecpts)
    in_vars = inputs === nothing ? exogenous : collect(Symbol, inputs)
    out_vars = outputs === nothing ? children_sorted : collect(Symbol, outputs)
    return Open(bn; inputs=in_vars, outputs=out_vars, validate=validate)
end

function CategoricalBayesianNetworks.bind_cpt(m::BayesModel, ecpt::EE.ElicitedCPT;
                                              atol::Real=DEFAULT_ATOL,
                                              renormalize::Bool=false)
    return EE.bind_elicited_cpt(m, ecpt; atol=atol, renormalize=renormalize)
end

function CategoricalBayesianNetworks.categorical_joint(ecpts::AbstractVector{<:EE.ElicitedCPT},
                                                       root_priors::AbstractDict{Symbol,
                                                                                 <:AbstractVector{<:Real}};
                                                       atol::Real=DEFAULT_ATOL)
    bn, exogenous, children_sorted = _build_elicited_bayesnet(ecpts)
    # Add root mechanisms for exogenous variables so the BayesModel is closed
    var_states = Dict{Symbol,Vector{Symbol}}()
    for ecpt in ecpts
        var_states[ecpt.child_name] = copy(ecpt.child_states)
        for (p, ps) in zip(ecpt.parent_names, ecpt.parent_states)
            var_states[p] = copy(ps)
        end
    end
    vars = [v => var_states[v] for v in vcat(exogenous, children_sorted)]
    mechs = vcat([v => Symbol[] for v in exogenous],
                 [ecpt.child_name => copy(ecpt.parent_names) for ecpt in ecpts])
    full_bn = bayesnet(vars...; mechanisms=mechs)
    m = BayesModel(full_bn)
    for v in exogenous
        haskey(root_priors, v) ||
            throw(ArgumentError("missing root prior for exogenous variable :$v"))
        m = bind_cpt(m, v => collect(Float64, root_priors[v]); atol=atol)
    end
    for ecpt in ecpts
        m = EE.bind_elicited_cpt(m, ecpt; atol=atol)
    end
    return categorical_joint(m; atol=atol)
end

end # module CategoricalBayesianNetworksElicitationExt
