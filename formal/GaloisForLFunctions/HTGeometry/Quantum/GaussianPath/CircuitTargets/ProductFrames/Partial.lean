import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Capture
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Entropy

/-! # A Fourier test with a second set of deleted labels

The first deletion makes all remaining frequencies distinct to a
known resolution. A separate deletion permits a circuit to fail a
few of the diagonal tests, with the exceptional labels chosen after
the visit. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ProductFrames
noncomputable section
open SpectralJets.MomentResponse.FiniteDates MeasureTheory

variable {d : ℕ}

def matchSet (E : Fin d → ℝ) (w : Fin d → ℂ) :=
  {t : ℝ | ∃ R : Finset (Fin d), R.card ≤ d/16 ∧ ∀ j ∉ R, ‖turn (E j) t-w j‖ ≤ 2/5}

/-- The estimate is uniform in both the complex targets and the origin. -/
theorem partial_duration (hd : 3 ≤ d) (E : Fin d → ℝ) (w : Fin d → ℂ)
    {S : Finset (Fin d)} (hs : S.card ≤ d/8) {δ T : ℝ} (hδ : 0 < δ) (he : spaced S E δ)
    (ht : 0 < T) (hp : 2*((4:ℝ)^d)^2 ≤ T*δ) (u : ℝ) :
    volume.real (matchSet E w ∩ Set.Icc u (u+T)) ≤ (2:ℝ)^d * (3/(3:ℝ)^(d-d/8-d/16))*T := by
  classical
  let I := {R : Finset (Fin d) // R.card ≤ d/16}
  let A (R : I) := hits (fun j : Kept (S∪R.val) => E j.val)
    (fun j => w j.val) ∩ Set.Icc u (u+T)
  have ha (R : I) : volume.real (A R) ≤ 3/(3:ℝ)^(d-d/8-d/16)*T := by
    have h : spaced (S∪R.val) E δ := by
      intro m hm hn hz
      exact he m hm hn (fun j hj => hz j (mem_union_left _ hj))
    have hl := card_union_le S R.val
    have hw := R.property
    have hc := kept_size (S∪R.val)
    have hpay : 2*((4:ℝ)^Fintype.card (Kept (S∪R.val)))^2 ≤ T*δ := by
      apply le_trans _ hp
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega)) _) (by norm_num)
    apply (hits_duration (fun j : Kept (S∪R.val) => E j.val) (fun j => w j.val) hδ (fun _ _ hn => energy_gap hd h hn) ht hpay u).trans
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))) ht.le
  have hsub : matchSet E w ∩ Set.Icc u (u+T) ⊆ ⋃ R : I, A R := by
    rintro t ⟨⟨R,hr,h⟩,ht'⟩
    refine Set.mem_iUnion.mpr ⟨⟨R,hr⟩,fun i => h i.val ?_,ht'⟩
    exact fun hi => i.property (mem_union_right _ hi)
  have hfin : volume (⋃ R : I, A R) ≠ ⊤ :=
    measure_ne_top_of_subset (Set.iUnion_subset fun _ => Set.inter_subset_right) measure_Icc_lt_top.ne
  apply (measureReal_mono hsub hfin).trans ((measureReal_iUnion_fintype_le A).trans _)
  apply (sum_le_sum (fun R _ => ha R)).trans
  have hcount : Fintype.card I ≤ 2^d := by
    apply (Fintype.card_subtype_le (fun R : Finset (Fin d) => R.card ≤ d/16)).trans_eq
    rw [Fintype.card_finset,Fintype.card_fin]
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hcount)
    (by positivity)) ht.le

#print axioms partial_duration

end
end GaloisForLFunctions.HTGeometry.ProductFrames
