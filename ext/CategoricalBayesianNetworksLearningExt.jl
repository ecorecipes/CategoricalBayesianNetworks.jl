module CategoricalBayesianNetworksLearningExt

using CategoricalBayesianNetworks
using CategoricalBayesianNetworks: Open, bayesnet, to_wiring_diagram, to_free_expression,
                                   free_generators, categorical_joint, syntax,
                                   DEFAULT_ATOL
import BayesianNetworkLearning as BNL

function CategoricalBayesianNetworks.Open(fit::BNL.DiscreteBNFit;
                                          inputs::AbstractVector{Symbol}=Symbol[],
                                          outputs::AbstractVector{Symbol}=Symbol[],
                                          validate::Bool=true)
    in_vec = collect(Symbol, inputs)
    in_set = Set(in_vec)
    order = BNL.topological_order(fit.dag)
    vars = [v => copy(fit.cpts[v].states) for v in order]
    mechs = [v => copy(fit.cpts[v].parents) for v in order if !(v in in_set)]
    bn = bayesnet(vars...; mechanisms=mechs, closed=false)
    return Open(bn; inputs=in_vec, outputs=collect(Symbol, outputs), validate=validate)
end

function CategoricalBayesianNetworks.to_wiring_diagram(fit::BNL.DiscreteBNFit;
                                                       inputs::AbstractVector{Symbol}=Symbol[],
                                                       outputs::AbstractVector{Symbol}=Symbol[])
    m = BNL.to_bayes_model(fit)
    return to_wiring_diagram(m; inputs=collect(Symbol, inputs),
                             outputs=collect(Symbol, outputs))
end

function CategoricalBayesianNetworks.to_free_expression(fit::BNL.DiscreteBNFit)
    return to_free_expression(BNL.to_bayes_model(fit))
end

function CategoricalBayesianNetworks.free_generators(fit::BNL.DiscreteBNFit)
    return free_generators(BNL.to_bayes_model(fit))
end

function CategoricalBayesianNetworks.categorical_joint(fit::BNL.DiscreteBNFit;
                                                       atol::Real=DEFAULT_ATOL)
    return categorical_joint(BNL.to_bayes_model(fit); atol=atol)
end

end # module CategoricalBayesianNetworksLearningExt
