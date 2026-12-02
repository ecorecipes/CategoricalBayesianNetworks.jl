using JET
using CategoricalBayesianNetworks
using Test

@testset "JET static analysis" begin
    JET.test_package(
        CategoricalBayesianNetworks;
        target_modules = (CategoricalBayesianNetworks,),
        toplevel_logger = nothing,
    )
end
