import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.RelativeMultiplicity.PhysicalContacts.GateRank

/-! # Coincidence classes after a low-dimensional phase correction -/
open Finset Set
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.CorrectedPairs
noncomputable section
variable {K I : Type} [Field K] [Algebra K ℂ] [Fintype I]

/-- Dividing phases by nonzero elements of a field of transcendence
degree at most m can remove at most m independent relative readings.
Only one generator per remaining class after the base class is needed. -/
theorem corrected_class_count (F : IntermediateField K ℂ) {k m : ℕ}
    (hF : Algebra.trdeg K F≤(m:Cardinal)) (p c : I→ℂ)
    (hp : ∀ i, p i≠0) (hc : ∀ i, c i≠0) (hmem : ∀ i, c i∈F)
    (b : I) (σ : Fin k→I) (hi : AlgebraicIndependent K (fun j => p (σ j)/p b)) :
    k+1 ≤ m+(Finset.univ.image (fun i => p i/c i)).card := by
  classical
  let q (i : I) := p i/c i
  let S := Finset.univ.image q
  let J := S.erase (q b)
  have hS (i : I) : q i∈S := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  let f : J→ℂ := fun j => j.val/q b
  let Y := IntermediateField.adjoin F (Set.range f)
  have incl {z : ℂ} (hz : z∈F) : z∈Y := Y.algebraMap_mem (⟨z,hz⟩:F)
  have hq (i : I) : q i/q b ∈Y := by
    by_cases hh : q i=q b
    · rw [hh,div_self (div_ne_zero (hp b) (hc b))]
      exact Y.one_mem
    · have hj : q i∈J := mem_erase.mpr ⟨hh,hS i⟩
      exact IntermediateField.subset_adjoin F _ (Set.mem_range_self (⟨q i,hj⟩:J))
  have hrel (i : I) : p i/p b∈Y := by
    have h := Y.mul_mem (hq i) (Y.div_mem (incl (hmem i)) (incl (hmem b)))
    have hid : q i/q b*(c i/c b)=p i/p b := by
      dsimp only [q]
      field_simp [hp b,hc b,hc i]
    exact hid ▸ h
  let y (i : Fin k) : Y := ⟨_,hrel (σ i)⟩
  letI : IsScalarTower K Y ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hI : AlgebraicIndependent K y := AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom K Y ℂ) hi
  letI : FaithfulSMul F Y := (faithfulSMul_iff_algebraMap_injective F Y).mpr (algebraMap F Y).injective
  have h := hI.cardinalMk_le_trdeg
  rw [Cardinal.mk_fin,←trdeg_add_eq K F (A:=Y)] at h
  have hJ := trdeg_intermediateFieldAdjoin_range_le (F:=F) f
  rw [Cardinal.mk_fintype] at hJ
  have hk : k ≤ m+Fintype.card J := by exact_mod_cast h.trans (add_le_add hF hJ)
  rw [Fintype.card_coe] at hk
  have hj : J.card+1=S.card := Finset.card_erase_add_one (hS b)
  change k+1 ≤ m+S.card
  omega

#print axioms corrected_class_count
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.CorrectedPairs
