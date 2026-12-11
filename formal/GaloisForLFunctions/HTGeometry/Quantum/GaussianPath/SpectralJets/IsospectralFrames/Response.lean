import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.PencilDegree

/-! # Every Walsh coefficient from paths through one positive mass vector -/

open Matrix Polynomial Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
noncomputable section
variable {K : ℕ}

def masses (T : Finset (Fin K)) (t : ℝ) (k : Fin K) : ℝ := 1 + t * mask T k

def response (r : ℕ) (d : Fin K → ℝ) (T : Finset (Fin K)) (c : (Fin K → Bool) → ℝ) :
    ℝ[X] := ∑ x, C (c x) * (affineMatrix (moments r d 1 x) (moments r d (mask T) x)).det

theorem response_degree (r : ℕ) (d : Fin K → ℝ) (T : Finset (Fin K))
    (c : (Fin K → Bool) → ℝ) : (response r d T c).natDegree ≤ T.card := by
  apply natDegree_sum_le_of_forall_le
  intro x _
  refine (natDegree_C_mul_le _ _).trans ?_
  obtain ⟨B,F,h⟩ := moments_factor r d T x
  rw [h]
  exact det_affine_degree _ _ _

theorem eval_response (r : ℕ) (d : Fin K → ℝ) (T : Finset (Fin K))
    (c : (Fin K → Bool) → ℝ) (t : ℝ) :
    eval t (response r d T c) = ∑ x, c x * (moments r d (masses T t) x).det := by
  rw [response,eval_finsetSum]
  refine sum_congr rfl fun x _ => ?_
  rw [eval_mul,eval_C,det_affine_eval]
  congr 2
  ext i j
  simp only [moments,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,of_apply,
    Pi.one_apply,mul_sum,←sum_add_distrib,masses]
  exact sum_congr rfl fun k _ => by ring

/-- Increase the selected masses together. The leading coefficient
only sees the selected nodes. -/
theorem coeff_response (d : Fin K → ℝ) (S : Finset (Fin K)) (c : (Fin K → Bool) → ℝ) :
    (response S.card d S c).coeff S.card = weight d S * ∑ x, c x * zSetSign S x := by
  rw [response,finsetSum_coeff,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [coeff_C_mul,det_affine_coeff,det_moments_mask]
  ring

/-- Vary the complementary masses instead. Extrapolation to their
common zero isolates the same coefficient at complementary degree. -/
theorem eval_complement (d : Fin K → ℝ) (S : Finset (Fin K)) (c : (Fin K → Bool) → ℝ) :
    eval (-1) (response S.card d Sᶜ c) = weight d S * ∑ x, c x * zSetSign S x := by
  have hm : masses Sᶜ (-1) = mask S := by
    funext i
    by_cases hi : i ∈ S <;> simp [masses,mask,hi]
  rw [eval_response,hm,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [det_moments_mask]
  ring

/-- Every nonzero balanced reading sees a nonzero polynomial of degree
at most half the number of spins. All paths start at the same masses. -/
theorem short_response {d : Fin K → ℝ} (hd : ∀ i, 0 < d i)
    (hi : Function.Injective fun i => d i ^ 2) (c : (Fin K → Bool) → ℝ)
    (hc : c ≠ 0) (hz : ∑ x, c x = 0) :
    ∃ (r : ℕ) (T : Finset (Fin K)), 0 < r ∧ r ≤ K ∧ T.card ≤ K / 2 ∧
      (response r d T c).natDegree ≤ T.card ∧ response r d T c ≠ 0 := by
  have hp : 0 < ∑ x, c x ^ 2 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hc
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨x,mem_univ _,sq_pos_of_ne_zero hx⟩
  obtain ⟨S,hS,hs⟩ := OrderedCrossings.real_moment c hz hp
  have he : weight d S * (∑ x, c x * zSetSign S x) ≠ 0 :=
    mul_ne_zero (weight_pos hd hi S).ne' (fun h => by rw [h] at hs; simp at hs; exact hp.not_ge hs)
  have hsK : S.card ≤ K := by simpa using card_le_univ S
  by_cases h : S.card ≤ K / 2
  · refine ⟨S.card,S,card_pos.mpr hS,hsK,h,response_degree _ _ _ _,fun hzero => he ?_⟩
    rw [←coeff_response,hzero,coeff_zero]
  · refine ⟨S.card,Sᶜ,card_pos.mpr hS,hsK,?_,response_degree _ _ _ _,fun hzero => he ?_⟩
    · rw [card_compl,Fintype.card_fin]
      omega
    · rw [←eval_complement,hzero,eval_zero]

#print axioms short_response
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
