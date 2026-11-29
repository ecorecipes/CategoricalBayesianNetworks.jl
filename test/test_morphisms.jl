using CategoricalBayesianNetworks: ACSetTransformation, is_natural

@testset "BayesNetMorphism and functorial kernel pushforward" begin
    bn_fine = bayesnet(:Rain => [:none, :drizzle, :heavy, :storm],
                       :Soil => [:parched, :dry, :moist, :wet],
                       :Yield => [:fail, :poor, :good];
                       mechanisms=[:Soil => :Rain, :Yield => (:Rain, :Soil)])

    bn_mid = bayesnet(:Rain => [:dry, :moderate, :intense],
                      :Soil => [:arid, :moist, :wet],
                      :Yield => [:low, :good];
                      mechanisms=[:Soil => :Rain, :Yield => (:Rain, :Soil)])

    bn_coarse = bayesnet(:Precip => [:low, :high],
                         :Moisture => [:dry, :wet],
                         :Crop => [:low, :good];
                         mechanisms=[:Moisture => :Precip, :Crop => (:Moisture, :Precip)])

    f_states = Dict(:Rain => Dict(:none => :dry, :drizzle => :moderate,
                                  :heavy => :intense, :storm => :intense),
                    :Soil => Dict(:parched => :arid, :dry => :arid, :moist => :moist,
                                  :wet => :wet),
                    :Yield => Dict(:fail => :low, :poor => :low, :good => :good))

    g_vmap = Dict(:Rain => :Precip, :Soil => :Moisture, :Yield => :Crop)
    g_states = Dict(:Rain => Dict(:dry => :low, :moderate => :low, :intense => :high),
                    :Soil => Dict(:arid => :dry, :moist => :wet, :wet => :wet),
                    :Yield => Dict(:low => :low, :good => :good))

    @testset "construction, identity, composition, and category laws" begin
        id_f = id_morphism(bn_fine)
        id_m = id_morphism(bn_mid)
        id_c = id_morphism(bn_coarse)

        @test id_f isa BayesNetMorphism
        @test dom(id_f) == bn_fine && codom(id_f) == bn_fine
        @test is_valid_morphism(id_f)
        @test is_natural(id_f.structural_map)
        @test !is_state_coarsening(id_f)
        @test id_f == bayesnet_morphism(bn_fine, bn_fine)
        @test hash(id_f) == hash(bayesnet_morphism(bn_fine, bn_fine))
        @test occursin("BayesNetMorphism", sprint(show, id_f))

        f = bayesnet_morphism(bn_fine, bn_mid; state_maps=f_states)
        g = bayesnet_morphism(bn_mid, bn_coarse; variable_map=g_vmap, state_maps=g_states)
        h = bayesnet_morphism(bn_coarse, bn_coarse;
                              state_maps=Dict(:Precip => Dict(:low => :high, :high => :low)))

        @test is_valid_morphism(f) && is_valid_morphism(g) && is_valid_morphism(h)
        @test is_natural(f.structural_map) && is_natural(g.structural_map)
        @test is_state_coarsening(f)
        @test is_state_coarsening(g)
        @test !is_state_coarsening(h) # bijection on states, not a coarsening

        # Left and right unit laws.
        @test compose_morphisms(id_f, f) == f
        @test compose_morphisms(f, id_m) == f
        @test compose_morphisms(id_m, g) == g
        @test compose_morphisms(g, id_c) == g

        # Associativity and Catlab compose forwarding.
        fg = compose_morphisms(f, g)
        gh = compose_morphisms(g, h)
        @test compose_morphisms(fg, h) == compose_morphisms(f, gh)
        @test compose(f, g, h) == compose_morphisms(fg, h)
        @test is_valid_morphism(fg)
        @test is_state_coarsening(fg)
        @test fg.variable_map == g_vmap
        @test fg.state_maps[:Rain] ==
              Dict(:none => :low, :drizzle => :low, :heavy => :high, :storm => :high)
        @test fg.state_maps[:Soil] ==
              Dict(:parched => :dry, :dry => :dry, :moist => :wet, :wet => :wet)
        @test fg.state_maps[:Yield] == Dict(:fail => :low, :poor => :low, :good => :good)

        # Callable state map and vector-of-pairs variable map convenience.
        f_fn = bayesnet_morphism(bn_fine, bn_mid;
                                 state_maps=Dict(:Rain => s -> s == :none ? :dry :
                                                               s == :drizzle ? :moderate :
                                                               :intense,
                                                 :Soil => [:parched => :arid, :dry => :arid,
                                                           :moist => :moist, :wet => :wet],
                                                 :Yield => s -> s == :good ? :good : :low))
        @test f_fn == f
    end

    @testset "renaming, embeddings, quotients, and validation errors" begin
        # Variable renaming (isomorphism): not a state coarsening.
        bn_ren = rename_variable(bn_coarse, :Precip => :Weather)
        m_ren = bayesnet_morphism(bn_coarse, bn_ren; variable_map=[:Precip => :Weather])
        @test is_valid_morphism(m_ren)
        @test !is_state_coarsening(m_ren)
        @test m_ren.variable_map[:Precip] == :Weather
        @test m_ren.variable_map[:Moisture] == :Moisture

        # Subnetwork embedding (non-surjective on variables, open source embeds into closed target).
        sub = bayesnet(:Precip => [:low, :high], :Moisture => [:dry, :wet];
                       mechanisms=[:Moisture => :Precip], closed=false)
        emb = bayesnet_morphism(sub, bn_coarse)
        @test is_valid_morphism(emb)
        @test !is_state_coarsening(emb)
        @test nparts(dom(emb.structural_map), :Variable) == 2
        @test nparts(codom(emb.structural_map), :Variable) == 3

        # Non-surjective state map (injection into richer state space): valid, not a coarsening.
        bn_small = bayesnet(:X => [:a, :b])
        bn_big = bayesnet(:X => [:a, :b, :c])
        m_inj = bayesnet_morphism(bn_small, bn_big)
        @test is_valid_morphism(m_inj)
        @test !is_state_coarsening(m_inj)

        # Error cases: missing edge in codomain, missing mechanism, unknown variable/state,
        # non-composable pair, non-natural ACSetTransformation.
        bn_no_edge = bayesnet(:Precip => [:low, :high], :Moisture => [:dry, :wet])
        @test_throws ArgumentError bayesnet_morphism(sub, bn_no_edge)

        bn_open_dst = bayesnet(:Precip => [:low, :high], :Moisture => [:dry, :wet];
                               closed=false)
        @test_throws ArgumentError bayesnet_morphism(sub, bn_open_dst)

        @test_throws UnknownVariableError bayesnet_morphism(bn_small, bn_big;
                                                            variable_map=Dict(:NoSuch => :X))
        @test_throws UnknownVariableError bayesnet_morphism(bn_small, bn_big;
                                                            variable_map=Dict(:X => :NoSuch))
        @test_throws UnknownStateError bayesnet_morphism(bn_small, bn_big;
                                                         state_maps=Dict(:X => Dict(:a => :nope,
                                                                                    :b => :b)))
        @test_throws ArgumentError compose_morphisms(id_morphism(bn_small),
                                                     id_morphism(bn_big))

        # Inner constructor rejects non-natural ACSetTransformation (state mapped to wrong variable).
        s_src = unlabel_bayesnet(bn_coarse)
        bad_s = copy(collect(1:nparts(bn_coarse, :State)))
        bad_s[1] = last(state_ids(bn_coarse, :Moisture))
        bad_tr = ACSetTransformation((Variable=collect(1:3), State=bad_s,
                                      Mechanism=collect(1:3), Input=collect(1:3)),
                                     s_src, s_src)
        @test !is_natural(bad_tr)
        @test_throws ArgumentError BayesNetMorphism(bn_coarse, bn_coarse, bad_tr,
                                                    Dict(:Precip => :Precip,
                                                         :Moisture => :Moisture,
                                                         :Crop => :Crop),
                                                    Dict(:Precip => Dict(:low => :low,
                                                                         :high => :high),
                                                         :Moisture => Dict(:dry => :dry,
                                                                           :wet => :wet),
                                                         :Crop => Dict(:low => :low,
                                                                       :good => :good)))

        # Mutating a network after morphism construction makes is_valid_morphism return false.
        bn_mut = deepcopy(bn_small)
        m_mut = id_morphism(bn_mut)
        @test is_valid_morphism(m_mut)
        add_variable!(bn_mut, :Extra; states=[:e])
        @test !is_valid_morphism(m_mut)
    end

    @testset "exact lumpability and functorial kernel pushforward" begin
        f = bayesnet_morphism(bn_fine, bn_mid; state_maps=f_states)
        g = bayesnet_morphism(bn_mid, bn_coarse; variable_map=g_vmap, state_maps=g_states)
        fg = compose_morphisms(f, g)

        # Build an exactly lumpable model on bn_fine with respect to both f and fg:
        # - Rain ∈ {:none, :drizzle} -> coarse :low; {:heavy, :storm} -> coarse :high
        # - Soil ∈ {:parched, :dry} -> coarse :dry; {:moist, :wet} -> coarse :wet
        # - Yield ∈ {:fail, :poor} -> coarse :low; {:good} -> coarse :good
        # Ensure P(Soil ∈ dry | Rain) and P(Soil ∈ wet | Rain) depend only on coarse Rain,
        # and P(Yield ∈ low | Rain, Soil) depends only on (coarse Rain, coarse Soil)!
        m_fine = BayesModel(bn_fine)
        m_fine = bind_cpt(m_fine, :Rain => [0.15, 0.25, 0.35, 0.25])
        # Soil | Rain (4 × 4, rows = Rain states, cols = Soil states)
        # For :none and :drizzle: P(dry_coarse = parched+dry) = 0.70, P(wet_coarse = moist+wet) = 0.30
        # For :heavy and :storm:  P(dry_coarse = parched+dry) = 0.20, P(wet_coarse = moist+wet) = 0.80
        # Also lumpable for f (Soil_mid = arid, moist, wet):
        # :none => [0.4, 0.3, 0.1, 0.2], :drizzle => [0.5, 0.2, 0.2, 0.1]
        # Notice both give mid-Soil = [0.7, 0.1/0.2...] — wait: for f, :none -> :dry and :drizzle -> :moderate
        # are distinct in bn_mid! So for f, we need :heavy and :storm (which merge to :intense in bn_mid)
        # to yield the same mid-Soil distribution [0.20, 0.35, 0.45]!
        soil_cpt = [0.40 0.30 0.10 0.20;  # :none    (mid :dry,      coarse :low)  -> mid [0.70, 0.10, 0.20], coarse [0.70, 0.30]
                    0.50 0.20 0.18 0.12;  # :drizzle (mid :moderate, coarse :low)  -> mid [0.70, 0.18, 0.12], coarse [0.70, 0.30]
                    0.12 0.08 0.35 0.45;  # :heavy   (mid :intense,  coarse :high) -> mid [0.20, 0.35, 0.45], coarse [0.20, 0.80]
                    0.05 0.15 0.35 0.45]  # :storm   (mid :intense,  coarse :high) -> mid [0.20, 0.35, 0.45], coarse [0.20, 0.80]
        m_fine = bind_cpt(m_fine, :Soil => soil_cpt)

        # Yield | (Rain, Soil) with shape (4, 4, 3):
        # P(Yield = :good | Rain, Soil) depends only on (coarse Rain, coarse Soil),
        # while splitting P(low) = P(:fail) + P(:poor) arbitrarily!
        yield_cpt = zeros(4, 4, 3)
        p_good = Dict((:low, :dry) => 0.20, (:low, :wet) => 0.55,
                      (:high, :dry) => 0.45, (:high, :wet) => 0.90)
        rain_states = states(bn_fine, :Rain)
        soil_states = states(bn_fine, :Soil)
        for (i, rs) in enumerate(rain_states), (j, ss) in enumerate(soil_states)
            pg = p_good[(fg.state_maps[:Rain][rs], fg.state_maps[:Soil][ss])]
            pl = 1.0 - pg
            # Vary the split between :fail and :poor across fine states.
            split = 0.3 + 0.1 * ((i + j) % 4)
            yield_cpt[i, j, 1] = split * pl
            yield_cpt[i, j, 2] = (1.0 - split) * pl
            yield_cpt[i, j, 3] = pg
        end
        m_fine = bind_cpt(m_fine, :Yield => yield_cpt)

        @test is_lumpable(f, m_fine)
        @test is_lumpable(fg, m_fine)

        # Functoriality: pushforward_kernels(g ∘ f, K) ≈ pushforward_kernels(g, pushforward_kernels(f, K))
        kf = pushforward_kernels(f, m_fine)
        @test is_lumpable(g, kf)
        k_fg_direct = pushforward_kernels(fg, m_fine)
        k_fg_step = pushforward_kernels(g, kf)
        @test Set(keys(k_fg_direct)) == Set(keys(k_fg_step)) ==
              Set([:Precip, :Moisture, :Crop])
        for v in (:Precip, :Moisture, :Crop)
            @test k_fg_direct[v] ≈ k_fg_step[v]
        end

        # Under exact lumpability, arbitrary fiber weights give the exact same kernels!
        alt_weights = Dict(:Rain => Dict(:none => 0.9, :drizzle => 0.1, :heavy => 0.8,
                                         :storm => 0.2),
                           :Soil => [0.7, 0.3, 0.1, 0.9])
        k_fg_weighted = pushforward_kernels(fg, m_fine; weights=alt_weights)
        for v in (:Precip, :Moisture, :Crop)
            @test k_fg_weighted[v] ≈ k_fg_direct[v]
        end

        # Joint and marginal preservation: pushforward(m, model) matches pushforward(m, joint(model))!
        m_coarse = pushforward(fg, m_fine)
        m_mid = pushforward(f, m_fine)
        m_coarse_step = pushforward(g, m_mid)

        J_fine = joint_distribution(m_fine)
        J_coarse_pushed = pushforward(fg, J_fine)
        J_coarse_model = joint_distribution(m_coarse;
                                            variables=[fg.variable_map[x]
                                                       for x in axis_names(J_fine.codom)])
        @test J_coarse_model ≈ J_coarse_pushed
        @test joint_distribution(m_coarse_step) ≈ joint_distribution(m_coarse)

        # Every single-variable marginal matches!
        for (v_src, v_dst) in fg.variable_map
            @test marginal(m_coarse, [v_dst]) ≈ pushforward(fg, marginal(m_fine, [v_src]))
        end

        # Provenance event recorded on model pushforward, and evidence pushed forward.
        @test last(history(m_coarse)).kind === :pushforward
        m_ev = observe(m_fine, :Rain => :storm)
        m_ev_coarse = pushforward(fg, m_ev)
        @test evidence(m_ev_coarse) == Dict(:Precip => :high)

        # Identity morphism pushforward is exact identity.
        id_ks = pushforward_kernels(id_morphism(bn_fine), m_fine)
        for v in (:Rain, :Soil, :Yield)
            @test id_ks[v] ≈ kernel(m_fine, v)
        end
    end

    @testset "non-lumpable weighted pushforward and exact Rationals" begin
        bn_a = bayesnet(:X => [:a1, :a2, :b], :Y => [:y1, :y2]; mechanisms=[:Y => :X])
        bn_b = bayesnet(:X => [:a, :b], :Y => [:y1, :y2]; mechanisms=[:Y => :X])
        m = bayesnet_morphism(bn_a, bn_b;
                              state_maps=Dict(:X => Dict(:a1 => :a, :a2 => :a, :b => :b)))
        @test is_state_coarsening(m)

        # Non-lumpable: P(Y=y1 | X=a1) = 0.9 != P(Y=y1 | X=a2) = 0.3
        kX = state(FiniteSpace(:X, [:a1, :a2, :b]), [1 // 5, 3 // 5, 1 // 5])
        kY = cpt([FiniteAxis(:X, [:a1, :a2, :b])], FiniteAxis(:Y, [:y1, :y2]),
                 [9//10 1//10; 3//10 7//10; 1//2 1//2])
        ks = Dict(:X => kX, :Y => kY)
        @test !is_lumpable(m, ks)

        # Default uniform fiber weights: (0.9 + 0.3)/2 = 0.6, exact Rational preserved!
        ku = pushforward_kernels(m, ks)
        @test eltype(ku[:X].table) <: Rational
        @test eltype(ku[:Y].table) <: Rational
        @test ku[:X].table == [4 // 5, 1 // 5]
        @test ku[:Y].table[:, 1] == [3 // 5, 2 // 5]
        @test ku[:Y].table[:, 2] == [1 // 2, 1 // 2]

        # True marginal prior as weights: P(a1 | a) = (1/5)/(4/5) = 1/4, P(a2 | a) = 3/4
        # => P(y1 | a) = 1/4 * 9/10 + 3/4 * 3/10 = 18/40 = 9/20!
        kw = pushforward_kernels(m, ks; weights=Dict(:X => kX))
        @test eltype(kw[:Y].table) <: Rational
        @test kw[:Y].table[:, 1] == [9 // 20, 11 // 20]

        # Using the true marginal prior as weights makes single-parent pushforward match the exact marginal!
        mod_a = bind_kernel(bind_kernel(BayesModel(bn_a), :X => kX), :Y => kY)
        mod_b = pushforward(m, mod_a; weights=Dict(:X => kX))
        @test marginal(mod_b, [:Y]) ≈ pushforward(m, marginal(mod_a, [:Y]))

        # Weight validation errors.
        @test_throws ArgumentError pushforward_kernels(m, ks;
                                                       weights=Dict(:X => [0.0, 0.0, 1.0]))
        @test_throws ArgumentError pushforward_kernels(m, ks;
                                                       weights=Dict(:X => [-0.1, 0.6, 0.5]))
    end
end
