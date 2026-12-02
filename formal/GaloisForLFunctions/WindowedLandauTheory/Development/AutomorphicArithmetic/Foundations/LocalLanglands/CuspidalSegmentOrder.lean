import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CuspidalSegmentData
import Mathlib.Data.List.Sort

/-! Linked cuspidal segments are ordered by the real central
exponent of their initial class. Every multisegment admits an
ordering with no earlier segment preceding a later one. -/

noncomputable section

open NumberField IsDedekindDomain WindowedLandauTheory.ConjugateSelfDual
open GlobalTheory.GLp GlobalTheory.WeilDeligne GlobalTheory.Reciprocity

namespace GlobalTheory.LocLanglands

variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A v}

local notation "Fv" => HeightOneSpectrum.adicCompletion E v

namespace Segment

def carrier (Δ : Segment Fv) : Set (IrrGL Fv) := Set.range Δ.term

def Linked (Δ Γ : Segment Fv) : Prop :=
  (∃ D : Segment Fv, D.carrier = Δ.carrier ∪ Γ.carrier) ∧
    ¬ Δ.carrier ⊆ Γ.carrier ∧ ¬ Γ.carrier ⊆ Δ.carrier

def Precedes (Δ Γ : Segment Fv) : Prop :=
  Linked Δ Γ ∧ ∃ k : ℕ, 0 < k ∧ Γ.first = Δ.first.unramifiedTwist v k

theorem lt_centralNormExponent_of_precedes {α : Weil h →* Fvˣ}
    (hα : IsLocalArtin E Ω (h := h) α) {Δ Γ : Segment Fv} (hD : Δ.Precedes Γ) :
    IrrGL.centralNormExponent (h := h) α Δ.first < IrrGL.centralNormExponent (h := h) α Γ.first := by
  obtain ⟨k, hk, he⟩ := hD.2
  rw [he, IrrGL.centralNormExponent_unramifiedTwist (h := h) hα Δ.first Δ.isCusp_first.1]
  exact lt_add_of_pos_right _ (Nat.cast_pos.mpr hk)

theorem exists_ordered_list {α : Weil h →* Fvˣ} (hα : IsLocalArtin E Ω (h := h) α)
    (m : Multiset (Segment Fv)) :
    ∃ l : List (Segment Fv), (l : Multiset (Segment Fv)) = m ∧
      l.Pairwise (fun Δ Γ => ¬ Δ.Precedes Γ) := by
  classical
  let exponent (Δ : Segment Fv) := IrrGL.centralNormExponent (h := h) α Δ.first
  let r (Δ Γ : Segment Fv) := exponent Γ ≤ exponent Δ
  letI : DecidableRel r := fun _ _ => Classical.propDecidable _
  letI : IsTrans (Segment Fv) r := ⟨fun _ _ _ h₁ h₂ => h₂.trans h₁⟩
  letI : Std.Total r := ⟨fun Δ Γ => le_total (exponent Γ) (exponent Δ)⟩
  let l := m.toList.mergeSort (fun Δ Γ => decide (r Δ Γ))
  have hp : l.Perm m.toList := List.mergeSort_perm _ _
  have hr : l.Pairwise r := List.pairwise_mergeSort' (r := r) _
  exact ⟨l, (Multiset.coe_eq_coe.mpr hp).trans (Multiset.coe_toList _),
    hr.imp fun hle hP => (not_lt_of_ge hle) (lt_centralNormExponent_of_precedes hα hP)⟩

end Segment

end GlobalTheory.LocLanglands

#print axioms GlobalTheory.LocLanglands.Segment.exists_ordered_list
