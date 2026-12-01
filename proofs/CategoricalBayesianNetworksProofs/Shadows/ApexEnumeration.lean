import CategoricalBayesianNetworksProofs.ApexEnumeration

/-!
# SA-Pass shadow module: exact output-first all-apex enumeration and support constraints

Claim `cbn.apex-enumeration`, from `Interpretation.enumerated_table_correct`,
`Interpretation.enumerated_table_normalized`, `Interpretation.copied_output_zero`, and
`Interpretation.pass_through_zero`.
-/

set_option autoImplicit false

noncomputable section

namespace CategoricalBayesianNetworksProofs.Shadows.ApexEnumeration

open OpenNet OpenNet.Interpretation

/-- All-apex enumeration equality, normalisation, and zero-support constraints on copied
outputs and pass-through inputs, restated abstractly. -/
abbrev Candidate : Prop :=
  (∀ (S : Signature) (I : Interpretation S) (X Y : Interface S) (f : Net X Y)
      (y : I.Boundary Y) (x : I.Boundary X),
      I.enumeratedTable f y x = I.kernel f x y) ∧
  (∀ (S : Signature) (I : Interpretation S) (X Y : Interface S) (f : Net X Y)
      (x : I.Boundary X),
      ∑ y : I.Boundary Y, I.enumeratedTable f y x = 1) ∧
  (∀ (S : Signature) (I : Interpretation S) (X Y : Interface S) (f : Net X Y)
      (x : I.Boundary X) (y : I.Boundary Y) (a b : Y.Port),
      f.output a = f.output b → y a ≠ y b → I.kernel f x y = 0) ∧
  (∀ (S : Signature) (I : Interpretation S) (X Y : Interface S) (f : Net X Y)
      (x : I.Boundary X) (y : I.Boundary Y) (a : Y.Port) (b : X.Port),
      f.output a = Sum.inl b → y a ≠ x b → I.kernel f x y = 0)

/-- The explicit all-apex sum of local factor products matching boundary input `x` and
output `y` equals the functor's kernel `I.kernel f x y`. -/
abbrev Shadow1 : Prop :=
  ∀ (S : Signature) (I : Interpretation S) (X Y : Interface S) (f : Net X Y)
      (y : I.Boundary Y) (x : I.Boundary X),
    letI := Classical.decEq (I.Boundary X)
    letI := Classical.decEq (I.Boundary Y)
    (∑ z : I.Assignment f.varType,
      if I.apexInput f z = x ∧ I.apexOutput f z = y then I.apexWeight f z else 0) =
      I.kernel f x y

/-- Summing the output-first enumerated table over all output assignments yields one. -/
abbrev Shadow2 : Prop :=
  ∀ (S : Signature) (I : Interpretation S) (X Y : Interface S) (f : Net X Y)
      (x : I.Boundary X),
    ∑ y : I.Boundary Y, I.enumeratedTable f y x = 1

/-- Inconsistent copied outputs and mismatched pass-through values have zero probability. -/
abbrev Shadow3 : Prop :=
  (∀ (S : Signature) (I : Interpretation S) (X Y : Interface S) (f : Net X Y)
      (x : I.Boundary X) (y : I.Boundary Y) (a b : Y.Port),
      f.output a = f.output b → y a ≠ y b → I.kernel f x y = 0) ∧
  (∀ (S : Signature) (I : Interpretation S) (X Y : Interface S) (f : Net X Y)
      (x : I.Boundary X) (y : I.Boundary Y) (a : Y.Port) (b : X.Port),
      f.output a = Sum.inl b → y a ≠ x b → I.kernel f x y = 0)

theorem forward1 : Candidate → Shadow1 := by
  intro h S I X Y f y x
  simpa only [enumeratedTable] using h.1 S I X Y f y x

theorem forward2 : Candidate → Shadow2 := fun h => h.2.1

theorem forward3 : Candidate → Shadow3 := fun h => ⟨h.2.2.1, h.2.2.2⟩

theorem backward : Shadow1 → Shadow2 → Shadow3 → Candidate := by
  intro h1 h2 h3
  refine ⟨?_, h2, h3.1, h3.2⟩
  intro S I X Y f y x
  simpa only [enumeratedTable] using h1 S I X Y f y x

/-- SA-Pass anchor: the cited theorems in `ApexEnumeration.lean` prove `Candidate` as stated. -/
theorem anchor : Candidate :=
  ⟨fun _ I _ _ f y x => I.enumerated_table_correct f y x,
   fun _ I _ _ f x => I.enumerated_table_normalized f x,
   fun _ I _ _ f x y a b hs hd => I.copied_output_zero f x y a b hs hd,
   fun _ I _ _ f x y a b ht hd => I.pass_through_zero f x y a b ht hd⟩

end CategoricalBayesianNetworksProofs.Shadows.ApexEnumeration
