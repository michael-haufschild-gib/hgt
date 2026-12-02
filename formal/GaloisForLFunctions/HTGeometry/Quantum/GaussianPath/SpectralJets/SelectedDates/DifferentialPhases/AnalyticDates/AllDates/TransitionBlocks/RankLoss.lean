import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.TransitionBlocks.IndependentMinor
import GaloisForLFunctions.HTGeometry.MatrixRankSubadditive

/-! # Rank lost by restoring the omitted spectral weights -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.TransitionBlocks
noncomputable section

variable {I J S F L : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype S] [DecidableEq S] [Field F] [Field L] [Algebra F L]

/-- Two weightings that agree off T differ by at most one rank per
level in T if each measured spectral projector has rank at most one. -/
theorem rank_change (W : I → Matrix S S F)
    (hW : ∀ i, ((algebraMap F L).mapMatrix (W i)).rank ≤ 1)
    (x y : I → L) (T : Finset I) (h : ∀ i∉T, y i = x i) :
    (reading (algebraMap F L) W y).rank ≤ (reading (algebraMap F L) W x).rank + T.card := by
  let A (i : I) := (y i-x i) • (algebraMap F L).mapMatrix (W i)
  have he : reading (algebraMap F L) W y =
      reading (algebraMap F L) W x + ∑ i∈T, A i := by
    apply sub_eq_iff_eq_add'.mp
    ext u v
    simp only [Matrix.sub_apply,reading,Matrix.sum_apply,←sum_sub_distrib,←mul_sub]
    have hz (i : I) (hi : i∉T) : algebraMap F L (W i u v)*(y i-x i)=0 := by rw [h i hi,sub_self,mul_zero]
    rw [←sum_subset (subset_univ T) (fun i _ hi => hz i hi)]
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [he]
  apply (rank_add_le_rank_add_rank _ _).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ i∈T, (A i).rank := rank_sum_le T A
    _ ≤ ∑ _i∈T, 1 := sum_le_sum fun i _ => (rank_smul_le ..).trans (hW i)
    _ = _ := by simp

/-- Keep the anchor fixed and fill all independent coordinates. Restoring
the physical phases can lose only one rank per remaining coordinate. -/
theorem anchored_minor_rank (σ : J ↪ I) (b : I) (hb : b∉Set.range σ)
    (W : I → Matrix S S F) (hW : ∀ i, ((algebraMap F L).mapMatrix (W i)).rank ≤ 1)
    (w : I → F) (hw : (reading (RingHom.id F) W w).det ≠ 0)
    (x : I → L) (hx : AlgebraicIndependent F (x ∘ σ)) (hxw : x b = algebraMap F L (w b)) :
    Fintype.card S ≤ (reading (algebraMap F L) W x).rank +
      (Fintype.card I-1-Fintype.card J) := by
  classical
  let y := fillWeights σ (x ∘ σ) (fun i => algebraMap F L (w i))
  let T := (univ.erase b) \ (univ.map σ)
  have hsub : univ.map σ ⊆ univ.erase b := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact mem_erase.mpr ⟨fun he => hb ⟨j,he⟩,mem_univ _⟩
  have hc : T.card=Fintype.card I-1-Fintype.card J := by
    rw [show T=(univ.erase b) \ (univ.map σ) from rfl,card_sdiff_of_subset hsub,
      card_erase_of_mem (mem_univ b),card_map,card_univ,card_univ]
  have hxy (i : I) (hi : i∉T) : y i=x i := by
    by_cases he : i=b
    · subst i
      simpa only [y,fillWeights,dif_neg hb] using hxw.symm
    · have hm : i∈univ.map σ := by
        by_contra hn
        exact hi (mem_sdiff.mpr ⟨mem_erase.mpr ⟨he,mem_univ _⟩,hn⟩)
      obtain ⟨j,_,rfl⟩ := mem_map.mp hm
      exact fillWeights_image σ _ _ j
  let A := reading (algebraMap F L) W y
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (independent_minor σ W w hw _ hx))
  rw [←A.rank_of_isUnit hu,←hc]
  exact rank_change W hW x y T hxy

#print axioms anchored_minor_rank
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.TransitionBlocks
