import CategoricalBayesianNetworksProofs.CopyDiscard
import CategoricalBayesianNetworksProofs.Examples

/-!
# SA-Pass shadow module: symmetric monoidal copy-discard syntax and non-Markov discard

Claim `cbn.monoidal-copy-discard`, from `Net.compose_acyclic`, `Net.tensor_acyclic`,
`OpenNet.monoidal`, `OpenNet.symmetric`, `OpenNet.copyDiscard`, `OpenNet.tensor_comp`,
`Examples.discard_not_natural`, and `Examples.hidden_scalar_not_identity`.
-/

set_option autoImplicit false

namespace CategoricalBayesianNetworksProofs.Shadows.MonoidalCopyDiscard

open CategoryTheory OpenNet

/-- Acyclicity closure, symmetric monoidal copy-discard category structure, interchange,
and the two concrete non-Markov witnesses, restated abstractly. -/
abbrev Candidate : Prop :=
  (∀ (S : Signature) (X Y Z : Interface S) (f : Net X Y) (g : Net Y Z),
      ∃ rank : f.Gen ⊕ g.Gen → ℕ, ∀ a b,
        Sum.inr b ∈ Sum.elim
          (fun a => (f.parents a).map (Net.left f g))
          (fun b => (g.parents b).map (Net.right f g)) a → rank b < rank a) ∧
  (∀ (S : Signature) (X Y X' Y' : Interface S) (f : Net X Y) (g : Net X' Y'),
      ∃ rank : f.Gen ⊕ g.Gen → ℕ, ∀ a b,
        Sum.inr b ∈ Sum.elim
          (fun a => (f.parents a).map (Net.tinl f g))
          (fun b => (g.parents b).map (Net.tinr f g)) a → rank b < rank a) ∧
  (∀ S : Signature,
      Nonempty (MonoidalCategory (Interface S)) ∧
      Nonempty (SymmetricCategory (Interface S)) ∧
      Nonempty (CopyDiscardCategory (Interface S))) ∧
  (∀ (S : Signature) (X Y Z X' Y' Z' : Interface S)
      (f : Hom X Y) (g : Hom X' Y') (h : Hom Y Z) (k : Hom Y' Z'),
      compose (tensor f g) (tensor h k) = tensor (compose f h) (compose g k)) ∧
  (ofNet Examples.mixed ≫ discard Examples.three ≠ discard Examples.one) ∧
  (ofNet Examples.hiddenScalar ≠ 𝟙 (Interface.empty Examples.signature))

/-- Sequential gluing and disjoint-union tensor both preserve acyclicity. -/
abbrev Shadow1 : Prop :=
  (∀ (S : Signature) (X Y Z : Interface S) (f : Net X Y) (g : Net Y Z),
      ∃ rank : f.Gen ⊕ g.Gen → ℕ, ∀ a b,
        Sum.inr b ∈ (f.comp g).parents a → rank b < rank a) ∧
  (∀ (S : Signature) (X Y X' Y' : Interface S) (f : Net X Y) (g : Net X' Y'),
      ∃ rank : f.Gen ⊕ g.Gen → ℕ, ∀ a b,
        Sum.inr b ∈ (f.tensor g).parents a → rank b < rank a)

/-- Interfaces over any signature form a symmetric monoidal copy-discard category whose
tensor obeys the interchange law. -/
abbrev Shadow2 : Prop :=
  (∀ S : Signature,
      Nonempty (MonoidalCategory (Interface S)) ∧
      Nonempty (SymmetricCategory (Interface S)) ∧
      Nonempty (CopyDiscardCategory (Interface S))) ∧
  (∀ (S : Signature) (X Y Z X' Y' Z' : Interface S)
      (f : Hom X Y) (g : Hom X' Y') (h : Hom Y Z) (k : Hom Y' Z'),
      compose (tensor f g) (tensor h k) = tensor (compose f h) (compose g k))

/-- Syntactic discard is not natural: discarding the outputs of `mixed` does not erase its
internal mechanisms. -/
abbrev Shadow3 : Prop :=
  ofNet Examples.mixed ≫ discard Examples.three ≠ discard Examples.one

/-- A closed network with a hidden mechanism is distinct from the empty identity network. -/
abbrev Shadow4 : Prop :=
  ofNet Examples.hiddenScalar ≠ 𝟙 (Interface.empty Examples.signature)

theorem forward1 : Candidate → Shadow1 := fun h => ⟨h.1, h.2.1⟩

theorem forward2 : Candidate → Shadow2 := fun h => ⟨h.2.2.1, h.2.2.2.1⟩

theorem forward3 : Candidate → Shadow3 := fun h => h.2.2.2.2.1

theorem forward4 : Candidate → Shadow4 := fun h => h.2.2.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate := fun h1 h2 h3 h4 =>
  ⟨h1.1, h1.2, h2.1, h2.2, h3, h4⟩

/-- SA-Pass anchor: the cited theorems prove `Candidate` as stated. -/
theorem anchor : Candidate :=
  ⟨fun _ _ _ _ f g => Net.compose_acyclic f g,
   fun _ _ _ _ _ f g => Net.tensor_acyclic f g,
   fun S => ⟨⟨OpenNet.monoidal (S := S)⟩, ⟨OpenNet.symmetric (S := S)⟩,
     ⟨OpenNet.copyDiscard (S := S)⟩⟩,
   fun _ _ _ _ _ _ _ f g h k => OpenNet.tensor_comp f g h k,
   Examples.discard_not_natural,
   Examples.hidden_scalar_not_identity⟩

end CategoricalBayesianNetworksProofs.Shadows.MonoidalCopyDiscard
