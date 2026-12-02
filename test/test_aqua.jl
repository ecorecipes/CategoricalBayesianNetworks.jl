using Aqua
using CategoricalBayesianNetworks
using CategoricalBayesianNetworks: AbstractBayesNet, BayesModel, BayesNetUntyped
using Test

@testset "Aqua package quality" begin
    # CategoricalBayesianNetworks is the Catlab layer of sibling package
    # BayesianNetworks (ADR 0009), so it intentionally defines structured-cospan
    # (`OpenBayesNet`, parameterized by `BayesNetUntyped`) and wiring-diagram
    # methods on these three `BayesianNetworks` types.
    Aqua.test_all(
        CategoricalBayesianNetworks;
        piracies = (treat_as_own = [AbstractBayesNet, BayesNetUntyped, BayesModel],),
    )
end
