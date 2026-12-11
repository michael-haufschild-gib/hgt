import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.CorrectedPairs.FieldClasses

/-! # Dimension lost to reconstructible spectral ratios -/
open Finset Matrix
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.ObservableTransport
open ReturnExcursions.OriginalWait.CorrectedPairs
open private class_corrections from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.CorrectedPairs.FieldClasses
noncomputable section

/-- If q takes at least D−L different values, all nonsingleton fibers
together contain at most 2L elements. -/
private theorem fewer_active {I : Type} [Fintype I] (q : I→ℂ) {L : ℕ}
    (h : Fintype.card I≤L+(univ.image q).card) :
    ∃ T : Finset I, T.card ≤ 2*L ∧ ∀ i j, i≠j → q i=q j → i∈T := by
  classical
  let S := univ.image q
  let F (v : ℂ) := univ.filter fun i => q i=v
  let T := S.biUnion (fun v => if 1<(F v).card then F v else ∅)
  have hpos (v : ℂ) (hv : v∈S) : 0 < (F v).card := by
    obtain ⟨i,hi,he⟩ := mem_image.mp hv
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
  have hmass : (∑ v∈S, ((F v).card-1))+S.card=Fintype.card I := calc
    _ = ∑ v∈S, (((F v).card-1)+1) := by simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    _ = ∑ v∈S, (F v).card := sum_congr rfl (fun v hv => by have := hpos v hv; omega)
    _ = _ := (card_eq_sum_card_image q univ).symm.trans card_univ
  refine ⟨T,?_,?_⟩
  · calc
      T.card ≤ ∑ v∈S, (if 1<(F v).card then F v else ∅).card := card_biUnion_le
      _ ≤ ∑ v∈S, 2*((F v).card-1) := by
        apply sum_le_sum
        intro v _
        split_ifs with hv
        · omega
        · simp
      _ = 2*(∑ v∈S, ((F v).card-1)) := (mul_sum ..).symm
      _ ≤ _ := by change Fintype.card I≤L+S.card at h; omega
  · intro i j hne he
    have hi : i∈F (q i) := mem_filter.mpr ⟨mem_univ _,rfl⟩
    have hj : j∈F (q i) := mem_filter.mpr ⟨mem_univ _,he.symm⟩
    have htwo := one_lt_card.mpr ⟨i,hi,j,hj,hne⟩
    exact mem_biUnion.mpr ⟨q i,mem_image_of_mem _ (mem_univ _),by rw [if_pos htwo]; exact hi⟩

/-- Active directed transitions touch at most two eigenlines per lost
independent relative phase. The field may include an adaptive circuit. -/
theorem active_line_count {K I : Type} [Field K] [Algebra K ℂ] [Fintype I]
    (F : IntermediateField K ℂ) {k m L : ℕ} (hF : Algebra.trdeg K F≤(m:Cardinal))
    (p : I→ℂ) (hp : ∀ i, p i≠0) (b : I) (σ : Fin k→I)
    (hi : AlgebraicIndependent K (fun j => p (σ j)/p b))
    (hL : Fintype.card I+m≤k+1+L) :
    ∃ T : Finset I, T.card ≤ 2*L ∧ ∀ i j, i≠j → p i/p j∈F → i∈T := by
  obtain ⟨c,hc,hm,he⟩ := class_corrections F p hp
  have h := corrected_class_count F hF p c hp hc hm b σ hi
  obtain ⟨T,hT,hcover⟩ := fewer_active (fun i => p i/c i) (L:=L) (by omega)
  exact ⟨T,hT,fun i j hij hmem => hcover i j hij (he i j hmem)⟩

#print axioms active_line_count
end
end GaloisForLFunctions.HTGeometry.ObservableTransport
