import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CuspidalSegmentOrder
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.NormalizedParabolicProduct
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.IrreducibleCosocle
import Mathlib.Data.List.FinRange

/-! A Langlands standard module induces from the cosocles of its ordered cuspidal segments. Its irreducible cosocle realizes that multisegment. -/

noncomputable section

open Matrix NumberField IsDedekindDomain Representation
open WindowedLandauTheory.ConjugateSelfDual
open GlobalTheory.GLp GlobalTheory.WeilDeligne GlobalTheory.Reciprocity

namespace GlobalTheory.LocLanglands

variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}

local notation "Fv" => HeightOneSpectrum.adicCompletion F v

def IsOrderedForm {m : ℕ} (Δ : Fin m → Segment Fv) (s : Multiset (Segment Fv)) : Prop :=
  Finset.univ.val.map Δ = s ∧ ∀ i j, i < j → ¬ (Δ i).Precedes (Δ j)

theorem exists_ordered_form
    {Ω : Type} [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {A : ValuationSubring Ω} {h : IsPlaceOver A v} {α : Weil h →* Fvˣ}
    (hα : IsLocalArtin F Ω (h := h) α) (s : Multiset (Segment Fv)) :
    ∃ (m : ℕ) (Δ : Fin m → Segment Fv), IsOrderedForm Δ s := by
  obtain ⟨l, hl, hp⟩ := Segment.exists_ordered_list (h := h) hα s
  refine ⟨l.length, l.get, ?_, fun i j hij => List.pairwise_iff_get.mp hp i j hij⟩
  rw [Finset.val_univ_fin, Multiset.map_coe, ← List.ofFn_eq_map, List.ofFn_get]
  exact hl

def IsLSeg (Δ : Segment Fv) (x : IrrGL Fv) : Prop :=
  ∃ hd : ∑ j, (Δ.term j).1 = x.1,
    IsCosocle x.2.rep.ρ (prodIrr v Δ.term (finSigmaFinEquiv.trans (finCongr hd)))

def LFactors {m : ℕ} (s : Multiset (Segment Fv)) (x : Fin m → IrrGL Fv) : Prop :=
  ∃ Δ : Fin m → Segment Fv, IsOrderedForm Δ s ∧ ∀ j, IsLSeg (Δ j) (x j)

def IsL (s : Multiset (Segment Fv)) (x : IrrGL Fv) : Prop :=
  ∃ (m : ℕ) (y : Fin m → IrrGL Fv) (hd : ∑ j, (y j).1 = x.1),
    LFactors s y ∧ IsCosocle x.2.rep.ρ (prodIrr v y (finSigmaFinEquiv.trans (finCongr hd)))

end GlobalTheory.LocLanglands

#print axioms GlobalTheory.LocLanglands.exists_ordered_form
