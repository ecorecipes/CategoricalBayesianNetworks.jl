using Catlab.CategoricalAlgebra: ACSetTransformation, force, is_natural, infer_acset_cat

@testset "Stratification via Catlab pullbacks" begin
    @testset "Unlabelled schema, TypedBayesNet, and pullback commutativity" begin
        bn = bayesnet(
            :Climate => [:dry, :wet], :Moisture => [:low, :high],
            :Vegetation => [:sparse, :dense];
            mechanisms = [:Moisture => :Climate, :Vegetation => :Moisture]
        )
        u = unlabel_bayesnet(bn)
        @test u isa BayesNetStruct
        @test nparts(u, :Variable) == 3
        @test nparts(u, :State) == 6
        @test nparts(u, :Mechanism) == 3
        @test nparts(u, :Input) == 2

        type_net = bn_type_net(;
            variable_types = [:local],
            edge_types = [:within => (:local => :local)]
        )
        @test nparts(type_net, :Variable) == 1
        @test nparts(type_net, :State) == 1
        @test nparts(type_net, :Mechanism) == 1
        @test nparts(type_net, :Input) == 1

        tm = typed_bayesnet(bn, type_net)
        ts = stratum_bayesnet([:north, :south], type_net)
        @test tm isa TypedBayesNet
        @test ts isa TypedBayesNet
        @test is_natural(tm.type_map)
        @test is_natural(ts.type_map)
        @test occursin("TypedBayesNet", sprint(show, tm))

        strat = stratify(tm, ts)
        @test strat isa StratifiedBayesNet
        @test occursin("StratifiedBayesNet", sprint(show, strat))
        @test validate(strat.network; closed = true, unique_names = true) === nothing
        @test is_natural(strat.proj1)
        @test is_natural(strat.proj2)

        # Genuine Catlab pullback commutativity: proj1 ⋅ f_model == proj2 ⋅ f_strata
        cat = infer_acset_cat(codom(tm.type_map))
        @test force(compose[cat](strat.proj1, tm.type_map)) ==
            force(compose[cat](strat.proj2, ts.type_map))
        # Structural apex matches labelled network part-for-part.
        @test unlabel_bayesnet(strat.network) == apex(strat.pullback_cone)

        @test nparts(strat.network, :Variable) == 6
        @test nparts(strat.network, :State) == 12
        @test nparts(strat.network, :Mechanism) == 6
        @test nparts(strat.network, :Input) == 4
        @test strat.variable_map[(:Climate, :north)] == :Climate_north
        @test strat.variable_map[(:Vegetation, :south)] == :Vegetation_south
        @test variable_name.(Ref(strat.network), parents(strat.network, :Moisture_north)) ==
            [:Climate_north]
        @test variable_name.(
            Ref(strat.network),
            parents(strat.network, :Vegetation_south)
        ) == [:Moisture_south]

        # Overload accepting explicit ACSetTransformation and NamedTuple/Dict specs.
        strat_map = stratify(bn, ts, tm.type_map)
        @test is_isomorphic(strat_map.network, strat.network)
        strat_nt = stratify(bn, ts, (variable_types = Dict(:Climate => :local),))
        @test is_isomorphic(strat_nt.network, strat.network)
        strat_dict = stratify(bn, ts, Dict(:Climate => :local))
        @test is_isomorphic(strat_dict.network, strat.network)

        # Non-natural transformation rejected by TypedBayesNet inner constructor.
        bad_type = bn_type_net(;
            variable_types = [:a, :b],
            edge_types = [:aa => (:a => :a), :bb => (:b => :b)]
        )
        bad_map = ACSetTransformation(
            (
                Variable = [1, 2, 1], State = [1, 1, 1, 1, 1, 1],
                Mechanism = [1, 2, 1], Input = [1, 1],
            ),
            unlabel_bayesnet(bn), unlabel_bayesnet(bad_type)
        )
        @test !is_natural(bad_map)
        @test_throws ArgumentError TypedBayesNet(bn, bad_type, bad_map)
    end

    @testset "Colimit preservation (pullback distributivity over ⋅ and ⊗)" begin
        # Two composable open networks f : [X] -> [Y] and g : [Y] -> [Z]
        f = Open(
            bayesnet(
                :X => [:x0, :x1], :Y => [:y0, :y1]; mechanisms = [:Y => :X],
                closed = false
            ); inputs = [:X], outputs = [:Y]
        )
        g = Open(
            bayesnet(
                :Y => [:y0, :y1], :Z => [:z0, :z1]; mechanisms = [:Z => :Y],
                closed = false
            ); inputs = [:Y], outputs = [:Z]
        )
        h = Open(
            bayesnet(
                :U => [:u0, :u1], :V => [:v0, :v1]; mechanisms = [:V => :U],
                closed = false
            ); inputs = [:U], outputs = [:V]
        )

        type_net = bn_type_net(;
            variable_types = [:local],
            edge_types = [:within => (:local => :local)]
        )
        S = stratum_bayesnet([:p1, :p2, :p3], type_net)

        # Sequential composition distributivity: stratify(f ⋅ g, S) ≅ stratify(f, S) ⋅ stratify(g, S)
        fg = f ⋅ g
        lhs_comp = stratify(typed_bayesnet(fg, type_net), S)
        sf = stratify(typed_bayesnet(f, type_net), S)
        sg = stratify(typed_bayesnet(g, type_net), S)
        rhs_comp = sf.network ⋅ sg.network

        @test validate(lhs_comp.network) === nothing
        @test validate(rhs_comp) === nothing
        @test inputs(lhs_comp.network) == inputs(rhs_comp) == [:X_p1, :X_p2, :X_p3]
        @test outputs(lhs_comp.network) == outputs(rhs_comp) == [:Z_p1, :Z_p2, :Z_p3]
        @test is_isomorphic(apex(lhs_comp.network), apex(rhs_comp))

        # Check multi-variable interface (stratum-major then interface order).
        f2 = Open(
            bayesnet(
                :A => [:a0, :a1], :B => [:b0, :b1], :C => [:c0, :c1];
                mechanisms = [:B => :A, :C => :A], closed = false
            ); inputs = [:A],
            outputs = [:B, :C]
        )
        g2 = Open(
            bayesnet(
                :B => [:b0, :b1], :C => [:c0, :c1], :D => [:d0, :d1];
                mechanisms = [:D => (:B, :C)], closed = false
            ); inputs = [:B, :C],
            outputs = [:D]
        )
        sf2 = stratify(f2, [:p1, :p2])
        sg2 = stratify(g2, [:p1, :p2])
        @test outputs(sf2.network) == [:B_p1, :C_p1, :B_p2, :C_p2]
        @test inputs(sg2.network) == [:B_p1, :C_p1, :B_p2, :C_p2]
        lhs2 = stratify(f2 ⋅ g2, [:p1, :p2])
        rhs2 = sf2.network ⋅ sg2.network
        @test inputs(lhs2.network) == inputs(rhs2) == [:A_p1, :A_p2]
        @test outputs(lhs2.network) == outputs(rhs2) == [:D_p1, :D_p2]
        @test is_isomorphic(apex(lhs2.network), apex(rhs2))

        # Tensor distributivity: stratify(f ⊗ h, S) ≅ stratify(f, S) ⊗ stratify(h, S)
        fh = f ⊗ h
        lhs_ten = stratify(typed_bayesnet(fh, type_net), S)
        sh = stratify(typed_bayesnet(h, type_net), S)
        rhs_ten = sf.network ⊗ sh.network

        @test validate(lhs_ten.network) === nothing
        @test validate(rhs_ten) === nothing
        @test is_isomorphic(apex(lhs_ten.network), apex(rhs_ten))
        @test sort(inputs(lhs_ten.network)) == sort(inputs(rhs_ten))
        @test sort(outputs(lhs_ten.network)) == sort(outputs(rhs_ten))

        # Open semantic commutativity under interpret for f ⋅ g.
        ky = cpt(
            [FiniteAxis(:X, [:x0, :x1])], FiniteAxis(:Y, [:y0, :y1]),
            [0.8 0.2; 0.3 0.7]
        )
        kz = cpt(
            [FiniteAxis(:Y, [:y0, :y1])], FiniteAxis(:Z, [:z0, :z1]),
            [0.9 0.1; 0.4 0.6]
        )
        k_fg = lift_kernels(lhs_comp, Dict(:Y => ky, :Z => kz); template = :independent)
        k_f = lift_kernels(sf, Dict(:Y => ky); template = :independent)
        k_g = lift_kernels(sg, Dict(:Z => kz); template = :independent)
        @test interpret(lhs_comp.network, k_fg) ≈
            compose_kernel(interpret(sf.network, k_f), interpret(sg.network, k_g))
    end

    @testset "Shared/global variable with stratified local variables" begin
        bn = bayesnet(
            :Climate => [:dry, :wet], :Moisture => [:low, :high],
            :Vegetation => [:sparse, :dense];
            mechanisms = [:Moisture => :Climate, :Vegetation => :Moisture]
        )

        # Ergonomic 1-liner
        strat = stratify(bn, [:north, :south]; shared_variables = [:Climate])
        @test validate(strat.network; closed = true, unique_names = true) === nothing
        @test sort(variable_names(strat.network)) ==
            [
            :Climate, :Moisture_north, :Moisture_south, :Vegetation_north,
            :Vegetation_south,
        ]
        @test nparts(strat.network, :Variable) == 5
        @test parents(strat.network, :Climate) == Int[]
        @test variable_name.(Ref(strat.network), parents(strat.network, :Moisture_north)) ==
            [:Climate]
        @test variable_name.(Ref(strat.network), parents(strat.network, :Moisture_south)) ==
            [:Climate]

        # Explicit typed construction with shared node + cross-stratum coupling
        type_net = bn_type_net(;
            variable_types = [:local, :global],
            edge_types = [
                :within => (:local => :local),
                :coupled => (:local => :local),
                :global_to_local => (:global => :local),
            ]
        )
        tm = typed_bayesnet(
            bn, type_net; variable_types = Dict(:Climate => :global),
            input_types = Dict((:Moisture => :Vegetation) => :coupled)
        )
        ts = stratum_bayesnet(
            [:north, :south], type_net;
            coupling = Dict(:coupled => [:north => :south]),
            shared_nodes = [:region => :global]
        )
        strat_c = stratify(tm, ts)
        @test validate(strat_c.network; closed = true, unique_names = true) === nothing
        @test strat_c.variable_map[(:Climate, :region)] == :Climate
        @test variable_name.(
            Ref(strat_c.network),
            parents(strat_c.network, :Vegetation_north)
        ) ==
            [:Moisture_north]
        @test variable_name.(
            Ref(strat_c.network),
            parents(strat_c.network, :Vegetation_south)
        ) ==
            [:Moisture_south, :Moisture_north]

        # With collapse_shared = false, shared node keeps its stratum suffix.
        strat_no_collapse = stratify(tm, ts; collapse_shared = false)
        @test strat_no_collapse.variable_map[(:Climate, :region)] == :Climate_region
        @test has_variable(strat_no_collapse.network, :Climate_region)

        # Open network with a shared input variable.
        obn = Open(
            bayesnet(
                :Climate => [:dry, :wet], :Moisture => [:low, :high];
                mechanisms = [:Moisture => :Climate], closed = false
            );
            inputs = [:Climate], outputs = [:Moisture]
        )
        ost = stratify(obn, [:north, :south]; shared_variables = [:Climate])
        @test validate(ost.network) === nothing
        @test inputs(ost.network) == [:Climate]
        @test outputs(ost.network) == [:Moisture_north, :Moisture_south]
    end

    @testset "Kernel-lifting templates (:independent, :pooled, :conditional_coupling)" begin
        bn = bayesnet(:A => [:low, :high], :B => [:low, :high]; mechanisms = [:B => :A])
        axA = FiniteAxis(:A, [:low, :high])
        axB = FiniteAxis(:B, [:low, :high])
        kA = state(FiniteSpace(axA), [0.6, 0.4])
        kB = cpt([axA], axB, [0.9 0.1; 0.2 0.8])
        base_ks = Dict{Symbol, FiniteKernel}(:A => kA, :B => kB)

        # 1. :independent — exact product joint matching categorical_joint and interpret
        strat_ind = stratify(bn, [:p1, :p2])
        ks_ind = lift_kernels(strat_ind, base_ks; template = :independent)
        @test all(is_stochastic, values(ks_ind))
        m_base = bind_kernel(BayesModel(bn), [:A => kA, :B => kB])
        j_base = categorical_joint(m_base)
        m_ind = BayesModel(strat_ind.network)
        for (v, k) in ks_ind
            m_ind = bind_kernel(m_ind, v => k)
        end
        j_cat = categorical_joint(m_ind)
        j_ref = joint_distribution(m_ind)
        @test j_cat ≈ j_ref
        # Independent marginals per stratum match base joint exactly.
        @test probability(marginal(m_ind, [:A_p1, :B_p1]), (:low, :low)) ≈
            probability(j_base, (:low, :low))
        @test probability(marginal(m_ind, [:A_p2, :B_p2]), (:high, :high)) ≈
            probability(j_base, (:high, :high))
        # Product factorization across strata (indexed by j_cat's topological axis order):
        assign = Dict(:A_p1 => :low, :B_p1 => :low, :A_p2 => :high, :B_p2 => :high)
        j_tuple = Tuple(assign[ax] for ax in axis_names(j_cat.codom))
        @test probability(j_cat, j_tuple) ≈
            probability(j_base, (:low, :low)) * probability(j_base, (:high, :high))

        # Per-stratum override in :independent
        kA_alt = state(FiniteSpace(axA), [0.25, 0.75])
        ks_override = lift_kernels(
            strat_ind, base_ks; template = :independent,
            per_stratum = Dict(:p2 => Dict(:A => kA_alt))
        )
        @test ks_override[:A_p1].table ≈ [0.6, 0.4]
        @test ks_override[:A_p2].table ≈ [0.25, 0.75]

        # Coupled topology: p1 -> p2 along A => B
        strat_coup = stratify(
            bn, [:p1, :p2]; coupled_edges = [:A => :B],
            coupling = [:p1 => :p2]
        )
        @test variable_name.(Ref(strat_coup.network), parents(strat_coup.network, :B_p2)) ==
            [:A_p2, :A_p1]

        # :independent must error when coupling produces multiple copies of a base parent.
        @test_throws ArgumentError lift_kernels(strat_coup, base_ks; template = :independent)

        # 2a. :pooled with uniform convex mixture
        ks_pool = lift_kernels(strat_coup, base_ks; template = :pooled)
        @test all(is_stochastic, values(ks_pool))
        kB2 = ks_pool[:B_p2]
        @test axis_names(kB2.dom) == [:A_p2, :A_p1]
        # When A_p2 = :low, A_p1 = :high -> 0.5 * [0.9, 0.1] + 0.5 * [0.2, 0.8] = [0.55, 0.45]
        @test probability(kB2, :low, (:low, :high)) ≈ 0.55
        @test probability(kB2, :high, (:low, :high)) ≈ 0.45
        @test probability(kB2, :low, (:low, :low)) ≈ 0.9
        @test probability(kB2, :high, (:high, :high)) ≈ 0.8

        # 2b. :pooled with explicit weights (Dict and Vector)
        ks_pool_w = lift_kernels(
            strat_coup, base_ks; template = :pooled,
            weights = Dict(:p2 => 0.75, :p1 => 0.25)
        )
        @test all(is_stochastic, values(ks_pool_w))
        @test probability(ks_pool_w[:B_p2], :low, (:low, :high)) ≈
            0.75 * 0.9 + 0.25 * 0.2
        ks_pool_vec = lift_kernels(
            strat_coup, base_ks; template = :pooled,
            weights = [0.75, 0.25]
        )
        @test ks_pool_vec[:B_p2] ≈ ks_pool_w[:B_p2]

        # 2c. :pooled with deterministic pool_fn (any-high rule)
        any_high = sts -> (:high in sts ? :high : :low)
        ks_pool_fn = lift_kernels(strat_coup, base_ks; template = :pooled, pool_fn = any_high)
        @test all(is_stochastic, values(ks_pool_fn))
        @test probability(ks_pool_fn[:B_p2], :low, (:low, :low)) ≈ 0.9
        @test probability(ks_pool_fn[:B_p2], :low, (:low, :high)) ≈ 0.2
        @test probability(ks_pool_fn[:B_p2], :low, (:high, :low)) ≈ 0.2
        @test probability(ks_pool_fn[:B_p2], :high, (:high, :high)) ≈ 0.8

        # 3a. :conditional_coupling with default mixing α = coupling_strength
        ks_cc = lift_kernels(
            strat_coup, base_ks; template = :conditional_coupling,
            coupling_strength = 0.3
        )
        @test all(is_stochastic, values(ks_cc))
        # Upstream p1 has no neighbor, stays pure local.
        @test ks_cc[:B_p1].table ≈ kB.table
        # Downstream p2: (1 - 0.3) * K_local(A_p2) + 0.3 * K_nbr(A_p1)
        @test probability(ks_cc[:B_p2], :low, (:low, :high)) ≈ 0.7 * 0.9 + 0.3 * 0.2
        @test probability(ks_cc[:B_p2], :high, (:high, :low)) ≈ 0.7 * 0.8 + 0.3 * 0.1

        # Exact Rational preservation in :conditional_coupling and :pooled!
        kA_q = state(FiniteSpace(axA), [3 // 5, 2 // 5])
        kB_q = cpt([axA], axB, [9 // 10 1 // 10; 1 // 5 4 // 5])
        ks_cc_q = lift_kernels(
            strat_coup, Dict(:A => kA_q, :B => kB_q);
            template = :conditional_coupling, coupling_strength = 1 // 4
        )
        @test eltype(ks_cc_q[:B_p2]) <: Rational
        @test ks_cc_q[:B_p2].table[1, 1, 2] == (3 // 4) * (9 // 10) + (1 // 4) * (1 // 5)

        # 3b. :conditional_coupling with custom coupling_fn
        custom_fn = (k, var, pdict, base_probs) -> begin
            if var === :B && k === :p2 && pdict[:A_p1] === :high
                return [0.05, 0.95]
            end
            return base_probs
        end
        ks_cc_fn = lift_kernels(
            strat_coup, base_ks; template = :conditional_coupling,
            coupling_fn = custom_fn
        )
        @test all(is_stochastic, values(ks_cc_fn))
        @test probability(ks_cc_fn[:B_p2], :high, (:low, :high)) ≈ 0.95
        @test probability(ks_cc_fn[:B_p2], :low, (:low, :low)) ≈ 0.9

        # Non-stochastic coupling_fn is rejected.
        bad_fn = (k, var, pdict, base_probs) -> [0.5, 0.9]
        @test_throws KernelNormalizationError lift_kernels(
            strat_coup, base_ks;
            template = :conditional_coupling,
            coupling_fn = bad_fn
        )
        @test_throws ArgumentError lift_kernels(strat_coup, base_ks; template = :unknown)
        @test_throws ArgumentError lift_kernels(
            strat_coup, base_ks;
            template = :conditional_coupling,
            coupling_strength = 1.5
        )
    end

    @testset "BayesModel stratification and ModelEvent(:stratify) provenance" begin
        bn = bayesnet(
            :Rain => [:no, :yes], :Grass => [:dry, :wet];
            mechanisms = [:Grass => :Rain]
        )
        m = BayesModel(bn)
        m = bind_kernel(m, :Rain => state(space(m, :Rain), [0.8, 0.2]))
        m = bind_cpt(m, :Grass => [0.95 0.05; 0.1 0.9])

        sm, witness = stratify_with_witness(
            m, [:field1, :field2];
            note = "two-field test"
        )
        @test sm isa BayesModel
        @test witness isa StratifiedBayesNet
        @test validate(sm; closed = true, unique_names = true, semantics = true) === nothing
        @test length(history(sm)) == 1
        ev = only(history(sm))
        @test ev.kind === :stratify
        @test ev.note == "two-field test"

        sm2 = stratify(m, [:field1, :field2]; note = "two-field test")
        @test sm2 == sm
        @test categorical_joint(sm) ≈ joint_distribution(sm)

        # Evidence and hard intervention preservation.
        m_iv = observe(do_intervention(m, :Rain => :yes), :Grass => :wet)
        sm_iv = stratify(m_iv, [:field1, :field2])
        @test length(history(sm_iv)) == 2
        @test last(history(sm_iv)).kind === :stratify
        @test evidence(sm_iv) == Dict(:Grass_field1 => :wet, :Grass_field2 => :wet)
        @test kernel_ref(syntax(sm_iv), mechanism_of(syntax(sm_iv), :Rain_field1)) ==
            PointMassRef(:yes)
        @test kernel_ref(syntax(sm_iv), mechanism_of(syntax(sm_iv), :Rain_field2)) ==
            PointMassRef(:yes)
        @test kernel(sm_iv, :Rain_field1).table == [0.0, 1.0]
        @test kernel(sm_iv, :Rain_field2).table == [0.0, 1.0]
    end
end
