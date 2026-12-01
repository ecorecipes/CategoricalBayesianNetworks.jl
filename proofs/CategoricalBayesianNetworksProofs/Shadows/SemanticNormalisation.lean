import CategoricalBayesianNetworksProofs.InterpretationFunctor

/-!
# SA-Pass shadow module: stochastic normalisation, tensor semantics, braided monoidal functor, and semantic discard

Claim `cbn.semantic-normalisation`, from `Interpretation.kernel_stochastic`,
`Interpretation.kernel_iso`, `Interpretation.kernel_tensor`, `Interpretation.braidedFunctor`,
and `Interpretation.semantic_discard`. The shadows unfold stochasticity to entrywise
nonnegativity and unit row sums, isomorphism invariance to entrywise equality, tensor
semantics to independent products alongside the braided strong monoidal structure, and
semantic discard erasure.
-/

set_option autoImplicit false

noncomputable section

namespace CategoricalBayesianNetworksProofs.Shadows.SemanticNormalisation

open CategoryTheory OpenNet OpenNet.Interpretation
open FiniteKernelsProofs.Finite

/-- Stochasticity, structural-isomorphism invariance, tensor factorisation, braided monoidal
structure, and semantic discard erasure, restated abstractly. -/
abbrev Candidate : Prop :=
  (∀ (S : Signature) (I : Interpretation S) (X Y : Interface S) (f : Net X Y),
      Kernel.Stochastic (I.kernel f)) ∧
  (∀ (S : Signature) (I : Interpretation S) (X Y : Interface S) (f g : Net X Y),
      Net.Iso f g → I.kernel f = I.kernel g) ∧
  (∀ (S : Signature) (I : Interpretation S) (X Y X' Y' : Interface S)
      (f : Net X Y) (g : Net X' Y')
      (x : I.Boundary X) (x' : I.Boundary X') (y : I.Boundary Y) (y' : I.Boundary Y'),
      I.kernel (f.tensor g) (Assignment.join I x x') (Assignment.join I y y') =
        I.kernel f x y * I.kernel g x' y') ∧
  (∀ (S : Signature) (I : Interpretation S), Nonempty I.functor.Braided) ∧
  (∀ (S : Signature) (I : Interpretation S) (X Y : Interface S) (f : X ⟶ Y),
      I.functor.map (f ≫ OpenNet.discard Y) = I.functor.map (OpenNet.discard X))

/-- Every open network's sum-product kernel is nonnegative and sums to one over outputs. -/
abbrev Shadow1 : Prop :=
  ∀ (S : Signature) (I : Interpretation S) (X Y : Interface S) (f : Net X Y)
      (x : I.Boundary X),
    (∀ y : I.Boundary Y, 0 ≤ I.kernel f x y) ∧ ∑ y : I.Boundary Y, I.kernel f x y = 1

/-- Structurally isomorphic networks have identical output kernels at every boundary pair. -/
abbrev Shadow2 : Prop :=
  ∀ (S : Signature) (I : Interpretation S) (X Y : Interface S) (f g : Net X Y),
    Nonempty (Net.Iso f g) → ∀ (x : I.Boundary X) (y : I.Boundary Y),
      I.kernel f x y = I.kernel g x y

/-- Disjoint-union tensor interprets as the independent product of kernels, and the semantic
functor is braided strong monoidal into `FinStoch`. -/
abbrev Shadow3 : Prop :=
  (∀ (S : Signature) (I : Interpretation S) (X Y X' Y' : Interface S)
      (f : Net X Y) (g : Net X' Y')
      (x : I.Boundary X) (x' : I.Boundary X') (y : I.Boundary Y) (y' : I.Boundary Y'),
      I.kernel (f.tensor g) (Assignment.join I x x') (Assignment.join I y y') =
        I.kernel f x y * I.kernel g x' y') ∧
  (∀ (S : Signature) (I : Interpretation S), Nonempty I.functor.Braided)

/-- Normalised interpretation erases hidden mechanisms semantically under discard without
altering syntactic equality. -/
abbrev Shadow4 : Prop :=
  ∀ (S : Signature) (I : Interpretation S) (X Y : Interface S) (f : X ⟶ Y),
    I.functor.map (f ≫ OpenNet.discard Y) = I.functor.map (OpenNet.discard X)

theorem forward1 : Candidate → Shadow1 := fun h S I X Y f x =>
  ⟨fun y => (h.1 S I X Y f).1 x y, (h.1 S I X Y f).2 x⟩

theorem forward2 : Candidate → Shadow2 := fun h S I X Y f g ⟨a⟩ x y =>
  congrFun (congrFun (h.2.1 S I X Y f g a) x) y

theorem forward3 : Candidate → Shadow3 := fun h => ⟨h.2.2.1, h.2.2.2.1⟩

theorem forward4 : Candidate → Shadow4 := fun h => h.2.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate := by
  intro h1 h2 h3 h4
  refine ⟨?_, ?_, h3.1, h3.2, h4⟩
  · intro S I X Y f
    exact ⟨fun x y => (h1 S I X Y f x).1 y, fun x => (h1 S I X Y f x).2⟩
  · intro S I X Y f g a
    funext x y
    exact h2 S I X Y f g ⟨a⟩ x y

/-- SA-Pass anchor: the cited theorems prove `Candidate` as stated. -/
theorem anchor : Candidate :=
  ⟨fun _ I _ _ f => I.kernel_stochastic f,
   fun _ I _ _ _ _ a => I.kernel_iso a,
   fun _ I _ _ _ _ f g x x' y y' => I.kernel_tensor f g x x' y y',
   fun _ I => ⟨I.braidedFunctor⟩,
   fun _ I _ _ f => I.semantic_discard f⟩

end CategoricalBayesianNetworksProofs.Shadows.SemanticNormalisation
