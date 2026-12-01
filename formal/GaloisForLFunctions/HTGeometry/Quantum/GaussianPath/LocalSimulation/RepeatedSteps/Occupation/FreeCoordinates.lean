import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ExactContacts.CoarseVisits.SpectralRatios.GateField
import GaloisForLFunctions.HTGeometry.TranscendenceSubfamilyExtraction
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # Independent physical phases left after fixing the entire step spectrum -/

open Set
namespace GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
open ExactContacts.CoarseVisits
noncomputable section

/-- A base field with at most b independent parameters consumes at most
b members of an independent family. The remaining coordinates can be
chosen from the original family itself. -/
theorem free_coordinates {I : Type} [Fintype I] (p : I → ℂ) (hi : AlgebraicIndependent ℚ p)
    (F : IntermediateField ℚ ℂ) {b : ℕ} (hb : Algebra.trdeg ℚ F≤b) :
    ∃ f : Fin (Fintype.card I-b) → I, AlgebraicIndependent F (p ∘ f) := by
  let L := IntermediateField.adjoin F (range p)
  let u (i : I) : L := ⟨p i,IntermediateField.subset_adjoin F _ (mem_range_self i)⟩
  have hu : AlgebraicIndependent ℚ u := AlgebraicIndependent.of_comp (L.val.restrictScalars ℚ) hi
  have h : (Fintype.card I : Cardinal)≤Algebra.trdeg ℚ L := by
    simpa only [Cardinal.mk_fintype] using hu.cardinalMk_le_trdeg
  letI : FaithfulSMul F L := (faithfulSMul_iff_algebraMap_injective F L).mpr (algebraMap F L).injective
  have hsum := trdeg_add_eq ℚ F (A:=L)
  apply exists_algebraicIndependent_subfamily p
  change ((Fintype.card I-b:ℕ):Cardinal)≤Algebra.trdeg F L
  by_contra! hh
  obtain ⟨m,hm⟩ := Cardinal.lt_aleph0.mp (hh.trans Cardinal.natCast_lt_aleph0)
  rw [hm,Nat.cast_lt] at hh
  have hd : (Fintype.card I:Cardinal)≤(b:Cardinal)+m := calc
    _ ≤ Algebra.trdeg ℚ L := h
    _ = _ := hsum.symm
    _ ≤ _ := by rw [hm]; exact add_le_add hb le_rfl
  have hd' : Fintype.card I≤b+m := by exact_mod_cast hd
  omega

/-- The whole spectrum of a circuit can be retained while freeing all
but sixteen physical eigenphase ratios per gate for independent tests. -/
theorem step_free_coordinates {K : ℕ} {I : Type} [Fintype I] (p : I → ℂ)
    (hi : AlgebraicIndependent ℚ p) (C : TwoQubitCircuit K) :
    ∃ F : IntermediateField ℚ ℂ, spectrum ℂ C.eval.val⊆F ∧
      ∃ f : Fin (Fintype.card I-C.gateCount*16) → I, AlgebraicIndependent F (p ∘ f) := by
  obtain ⟨F,hF,hy⟩ := circuit_spectral_field C
  exact ⟨F,hy,free_coordinates p hi F hF⟩

#print axioms step_free_coordinates
end
end GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
