import CategoricalBayesianNetworksProofs.Legged
import CategoricalBayesianNetworksProofs.Pushout

/-!
# SA-Pass shadow module: legged representation faithfulness and attributed apex pushout

Claim `cbn.legged-apex`, from `Legged.representation_faithful`, `Net.normalise_roundtrip`,
`Legged.representation_iso`, and `Net.apex_pushout`. The shadows separate faithfulness of
normalisation, both roundtrip structural isomorphisms, and existence versus uniqueness of
the attributed apex pushout factorisation.
-/

set_option autoImplicit false

namespace CategoricalBayesianNetworksProofs.Shadows.LeggedAndApexPushout

open OpenNet OpenNet.Net

/-- Faithfulness of general legged normalisation, both roundtrips, and the attributed apex
pushout universal property, restated abstractly. -/
abbrev Candidate : Prop :=
  (∀ (S : Signature) (X Y : Interface S) (N M : Legged X Y),
      ofNet N.normalise = ofNet M.normalise ↔ Nonempty (Legged.Iso N M)) ∧
  (∀ (S : Signature) (X Y : Interface S) (f : Net X Y),
      Nonempty (Net.Iso f.toLegged.normalise f)) ∧
  (∀ (S : Signature) (X Y : Interface S) (N : Legged X Y),
      Nonempty (Legged.Iso N.normalise.toLegged N)) ∧
  (∀ (S : Signature) (X Y Z A B : Interface S) (f : Net X Y) (g : Net Y Z) (h : Net A B)
      (u : ApexMap f h) (v : ApexMap g h),
      (∀ y, u.vars (f.output y) = v.vars (Sum.inl y)) →
      ∃! m : ApexMap (f.comp g) h,
        (∀ x, m.vars (left f g x) = u.vars x) ∧
        (∀ y, m.vars (right f g y) = v.vars y) ∧
        (∀ a, m.gens (Sum.inl a) = u.gens a) ∧
        (∀ b, m.gens (Sum.inr b) = v.gens b))

/-- Canonical-arrow equality on normalised legged networks holds if and only if the general
legged networks are structurally isomorphic. -/
abbrev Shadow1 : Prop :=
  (∀ (S : Signature) (X Y : Interface S) (N M : Legged X Y),
      ofNet N.normalise = ofNet M.normalise → Nonempty (Legged.Iso N M)) ∧
  (∀ (S : Signature) (X Y : Interface S) (N M : Legged X Y),
      Nonempty (Legged.Iso N M) → ofNet N.normalise = ofNet M.normalise)

/-- Both roundtrips between canonical nets and general legged representations are structural
isomorphisms. -/
abbrev Shadow2 : Prop :=
  (∀ (S : Signature) (X Y : Interface S) (f : Net X Y),
      Nonempty (Net.Iso f.toLegged.normalise f)) ∧
  (∀ (S : Signature) (X Y : Interface S) (N : Legged X Y),
      Nonempty (Legged.Iso N.normalise.toLegged N))

/-- Existence of the attributed apex pushout factorisation preserving variables, generators,
labels, types, targets, and ordered parent lists. -/
abbrev Shadow3 : Prop :=
  ∀ (S : Signature) (X Y Z A B : Interface S) (f : Net X Y) (g : Net Y Z) (h : Net A B)
      (u : ApexMap f h) (v : ApexMap g h),
    (∀ y, u.vars (f.output y) = v.vars (Sum.inl y)) →
    ∃ m : ApexMap (f.comp g) h,
      (∀ x, m.vars (left f g x) = u.vars x) ∧
      (∀ y, m.vars (right f g y) = v.vars y) ∧
      (∀ a, m.gens (Sum.inl a) = u.gens a) ∧
      (∀ b, m.gens (Sum.inr b) = v.gens b)

/-- Uniqueness of the attributed apex pushout factorisation. -/
abbrev Shadow4 : Prop :=
  ∀ (S : Signature) (X Y Z A B : Interface S) (f : Net X Y) (g : Net Y Z) (h : Net A B)
      (m m' : ApexMap (f.comp g) h),
    (∀ x, m.vars (left f g x) = m'.vars (left f g x)) →
    (∀ y, m.vars (right f g y) = m'.vars (right f g y)) →
    (∀ a, m.gens (Sum.inl a) = m'.gens (Sum.inl a)) →
    (∀ b, m.gens (Sum.inr b) = m'.gens (Sum.inr b)) →
    m = m'

theorem forward1 : Candidate → Shadow1 := fun h =>
  ⟨fun S X Y N M heq => (h.1 S X Y N M).mp heq,
   fun S X Y N M hiso => (h.1 S X Y N M).mpr hiso⟩

theorem forward2 : Candidate → Shadow2 := fun h => ⟨h.2.1, h.2.2.1⟩

theorem forward3 : Candidate → Shadow3 := by
  intro h S X Y Z A B f g hnet u v hcompat
  obtain ⟨m, hm, _⟩ := h.2.2.2 S X Y Z A B f g hnet u v hcompat
  exact ⟨m, hm⟩

theorem forward4 : Candidate → Shadow4 := by
  intro h S X Y Z A B f g hnet m m' hvl hvr hgl hgr
  let u : ApexMap f hnet := {
    vars := fun x => m.vars (left f g x)
    gens := fun a => m.gens (Sum.inl a)
    typed := fun x => (m.typed (left f g x)).trans (left_typed f g x)
    labels := fun a => m.labels (Sum.inl a)
    targets := fun a => m.targets (Sum.inl a)
    parents := fun a => by
      simpa [Net.comp, List.map_map, Function.comp_def] using m.parents (Sum.inl a)
  }
  let v : ApexMap g hnet := {
    vars := fun y => m.vars (right f g y)
    gens := fun b => m.gens (Sum.inr b)
    typed := fun y => (m.typed (right f g y)).trans (right_typed f g y)
    labels := fun b => m.labels (Sum.inr b)
    targets := fun b => m.targets (Sum.inr b)
    parents := fun b => by
      simpa [Net.comp, List.map_map, Function.comp_def] using m.parents (Sum.inr b)
  }
  obtain ⟨n, _, huniq⟩ := h.2.2.2 S X Y Z A B f g hnet u v
    (fun y => congrArg m.vars (gluing_commutes f g y))
  have hm := huniq m ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hm' := huniq m' ⟨fun x => (hvl x).symm, fun y => (hvr y).symm,
    fun a => (hgl a).symm, fun b => (hgr b).symm⟩
  exact hm.trans hm'.symm

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate := by
  intro h1 h2 h3 h4
  refine ⟨fun S X Y N M => ⟨h1.1 S X Y N M, h1.2 S X Y N M⟩, h2.1, h2.2, ?_⟩
  intro S X Y Z A B f g hnet u v hcompat
  obtain ⟨m, hm⟩ := h3 S X Y Z A B f g hnet u v hcompat
  refine ⟨m, hm, fun m' hm' => h4 S X Y Z A B f g hnet m' m
    (fun x => (hm'.1 x).trans (hm.1 x).symm)
    (fun y => (hm'.2.1 y).trans (hm.2.1 y).symm)
    (fun a => (hm'.2.2.1 a).trans (hm.2.2.1 a).symm)
    (fun b => (hm'.2.2.2 b).trans (hm.2.2.2 b).symm)⟩

/-- SA-Pass anchor: the cited theorems prove `Candidate` as stated. -/
theorem anchor : Candidate :=
  ⟨fun _ _ _ N M => Legged.representation_faithful N M,
   fun _ _ _ f => ⟨Net.normalise_roundtrip f⟩,
   fun _ _ _ N => ⟨Legged.representation_iso N⟩,
   fun _ _ _ _ _ _ f g h u v hc => Net.apex_pushout f g h u v hc⟩

end CategoricalBayesianNetworksProofs.Shadows.LeggedAndApexPushout
