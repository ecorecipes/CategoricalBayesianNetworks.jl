# API Reference

This page documents every name defined and exported by `CategoricalBayesianNetworks.jl`,
including open Bayesian networks, pushout/coproduct composition, wiring diagrams,
categorical evaluation, cospan certificates, pullback-based stratification
([`SchBayesNetStruct`](@ref), [`BayesNetStruct`](@ref), [`unlabel_bayesnet`](@ref),
[`TypedBayesNet`](@ref), [`bn_type_net`](@ref), [`typed_bayesnet`](@ref),
[`stratum_bayesnet`](@ref), [`StratifiedBayesNet`](@ref), [`stratify`](@ref),
[`stratify_with_witness`](@ref), and [`lift_kernels`](@ref)), and first-class morphisms
with state coarsening and functorial kernel pushforward ([`BayesNetMorphism`](@ref),
[`bayesnet_morphism`](@ref), [`id_morphism`](@ref), [`compose_morphisms`](@ref),
[`is_valid_morphism`](@ref), [`is_state_coarsening`](@ref), [`is_lumpable`](@ref),
[`pushforward_kernels`](@ref), and [`pushforward`](@ref)).

```@autodocs
Modules = [CategoricalBayesianNetworks]
```
