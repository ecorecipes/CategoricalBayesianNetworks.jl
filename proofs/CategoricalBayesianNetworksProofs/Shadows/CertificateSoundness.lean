import CategoricalBayesianNetworksProofs.LocalTables
import CategoricalBayesianNetworksProofs.CertificateJSON

/-!
# SA-Pass shadow module: checked raw network certificates, local CPT tables, and JSON reader

Claim `cbn.certificate-soundness`, from `RawCertificate.Network.check_iff`,
`normalized_acyclic`, `certificate_semantics_iso`, `LocalTables.checked_table_normalized`,
`dimension_checked`, `JSON.read_preserves_decoded`, `JSON.read_sound`, `JSON.index_value`,
`JSON.reference_roundtrip`, and `JSON.stateRow_roundtrip`.
-/

set_option autoImplicit false

noncomputable section

namespace CategoricalBayesianNetworksProofs.Shadows.CertificateSoundness

open Lean (Json)
open OpenNet OpenNet.RawCertificate

/-- The raw certificate checker, local CPT normalisation, and strict JSON certificate reader
soundness theorems, restated abstractly. -/
abbrev Candidate : Prop :=
  (∀ N : Network, N.check = true ↔ N.Valid) ∧
  (∀ (N : Network) (h : N.check = true) (a : (N.normalize h).Gen),
      ¬ Relation.TransGen (fun u v => Sum.inr u ∈ (N.normalize h).parents v) a a) ∧
  (∀ (N M : Network) (hN : N.check = true) (hM : M.check = true)
      (hdom : N.dom = M.dom) (hcod : N.cod = M.cod),
      Net.Iso (hdom ▸ hcod ▸ N.normalize hN) (M.normalize hM) →
      ∀ I : Interpretation signature,
      I.kernel (hdom ▸ hcod ▸ N.normalize hN) = I.kernel (M.normalize hM)) ∧
  (∀ (T : LocalTables) (N : Network) (h : N.check = true)
      (x : T.interpretation.Boundary N.dom),
      ∑ y, T.interpretation.enumeratedTable (N.normalize h) y x = 1) ∧
  (∀ N : Network, N.check = true → ∀ v : Fin N.variableCount,
      dimension (N.attrs v) = (N.states v).length) ∧
  (∀ (text : String) (N : Network),
      JSON.read text = .ok N →
        ∃ j, CertificateSyntax.parse text = .ok j ∧ JSON.network j = .ok N ∧ N.Valid) ∧
  (∀ (bound : Nat) (j : Json) (i : Fin bound),
      JSON.index bound j = .ok i → JSON.natural j = .ok i.val) ∧
  (∀ r : Reference, JSON.reference (JSON.referenceJson r) = .ok r) ∧
  (∀ r : StateRow, JSON.stateRow (JSON.stateRowJson r) = .ok r)

/-- Executable `Network.check` decides `Network.Valid`, and accepted normalised networks are
acyclic with renumbering-invariant semantics. -/
abbrev Shadow1 : Prop :=
  (∀ N : Network, N.check = true → N.Valid) ∧
  (∀ N : Network, N.Valid → N.check = true) ∧
  (∀ (N : Network) (h : N.check = true) (a : (N.normalize h).Gen),
      ¬ Relation.TransGen (fun u v => Sum.inr u ∈ (N.normalize h).parents v) a a) ∧
  (∀ (N M : Network) (hN : N.check = true) (hM : M.check = true)
      (hdom : N.dom = M.dom) (hcod : N.cod = M.cod),
      Net.Iso (hdom ▸ hcod ▸ N.normalize hN) (M.normalize hM) →
      ∀ I : Interpretation signature,
      I.kernel (hdom ▸ hcod ▸ N.normalize hN) = I.kernel (M.normalize hM))

/-- Local CPT table families normalise the enumerated table of every accepted certificate
and match the exact declared state counts on every variable. -/
abbrev Shadow2 : Prop :=
  (∀ (T : LocalTables) (N : Network) (h : N.check = true)
      (x : T.interpretation.Boundary N.dom),
      ∑ y, T.interpretation.enumeratedTable (N.normalize h) y x = 1) ∧
  (∀ N : Network, N.check = true → ∀ v : Fin N.variableCount,
      dimension (N.attrs v) = (N.states v).length)

/-- Strict JSON certificate reading preserves the exact parsed and decoded network record and
guarantees `Network.Valid`. -/
abbrev Shadow3 : Prop :=
  (∀ (text : String) (N : Network),
      JSON.read text = .ok N →
        ∃ j, CertificateSyntax.parse text = .ok j ∧ JSON.network j = .ok N) ∧
  (∀ (text : String) (N : Network), JSON.read text = .ok N → N.Valid)

/-- Bounded indices preserve their exact natural value, and structured reference and state-row
JSON codecs roundtrip exactly. -/
abbrev Shadow4 : Prop :=
  (∀ (bound : Nat) (j : Json) (i : Fin bound),
      JSON.index bound j = .ok i → JSON.natural j = .ok i.val) ∧
  (∀ r : Reference, JSON.reference (JSON.referenceJson r) = .ok r) ∧
  (∀ r : StateRow, JSON.stateRow (JSON.stateRowJson r) = .ok r)

theorem forward1 : Candidate → Shadow1 := fun h =>
  ⟨fun N hc => (h.1 N).mp hc, fun N hv => (h.1 N).mpr hv, h.2.1, h.2.2.1⟩

theorem forward2 : Candidate → Shadow2 := fun h => ⟨h.2.2.2.1, h.2.2.2.2.1⟩

theorem forward3 : Candidate → Shadow3 := by
  intro h
  refine ⟨?_, ?_⟩
  · intro text N hr
    obtain ⟨j, hp, hn, _⟩ := h.2.2.2.2.2.1 text N hr
    exact ⟨j, hp, hn⟩
  · intro text N hr
    obtain ⟨_, _, _, hv⟩ := h.2.2.2.2.2.1 text N hr
    exact hv

theorem forward4 : Candidate → Shadow4 := fun h =>
  ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate := by
  intro h1 h2 h3 h4
  refine ⟨fun N => ⟨h1.1 N, h1.2.1 N⟩, h1.2.2.1, h1.2.2.2, h2.1, h2.2, ?_,
    h4.1, h4.2.1, h4.2.2⟩
  intro text N hr
  obtain ⟨j, hp, hn⟩ := h3.1 text N hr
  exact ⟨j, hp, hn, h3.2 text N hr⟩

/-- SA-Pass anchor: the cited theorems prove `Candidate` as stated. -/
theorem anchor : Candidate :=
  ⟨fun N => N.check_iff,
   fun N h a => N.normalized_acyclic h a,
   fun N M hN hM hdom hcod a I => Network.certificate_semantics_iso N M hN hM hdom hcod a I,
   fun T N h x => T.checked_table_normalized N h x,
   fun N h v => RawCertificate.dimension_checked N h v,
   fun _ _ hr => JSON.read_preserves_decoded hr,
   fun _ _ _ hi => JSON.index_value hi,
   fun r => JSON.reference_roundtrip r,
   fun r => JSON.stateRow_roundtrip r⟩

end CategoricalBayesianNetworksProofs.Shadows.CertificateSoundness
