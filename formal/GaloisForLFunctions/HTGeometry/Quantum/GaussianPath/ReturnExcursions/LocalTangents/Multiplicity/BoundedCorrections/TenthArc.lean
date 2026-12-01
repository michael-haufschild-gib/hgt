import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.LocalTangents.Multiplicity.BoundedCorrections.ClusterPulse

/-! # Circuit gain at the physical tolerance from near-edge eigenphases -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
noncomputable section
private abbrev Bits (N : ℕ) := Fin N → Bool
private abbrev Reg (N : ℕ) := Matrix (Bits N) (Bits N) ℂ

/-- Eigenphases within γ in real part of the edge of the 1/10 error ball. -/
def edgeLevels {I : Type*} [Fintype I] (u : I → ℂ) (γ : ℝ) : Finset I :=
  univ.filter fun j => (u j).re < 199/200+γ

/-- A 1/10 fit with r eigenphases near the two arc edges can be improved
by an explicit amount using at most (r²+1)(2N+1) gates in any energy basis.
Only the levels within the chosen real-part margin consume gate budget. -/
theorem tenth_arc_gain {N : ℕ} (hN : 2≤N) (V : unitary (Reg N)) (u : Bits N → ℂ)
    (hu : ∀ i, ‖u i‖=1) (hbase : ∀ i, 199/200≤(u i).re) (γ : ℝ) (hγ : 0≤γ) (hsmall : γ≤1/400) :
    let b := (16*(2:ℝ)^N)⁻¹
    let J := edgeLevels u γ
    HasProjectiveCircuitApproximation N (Real.sqrt ((1/10:ℝ)^2-(γ*b/64)*b))
      ((J.card^2+1)*(2*N+1)) (V.val*diagonal u*star V.val) := by
  intro b J
  let D := (2:ℝ)^N
  have hD : 0<D := by dsimp [D]; positivity
  have hD1 : 1≤D := one_le_pow₀ (by norm_num)
  have hb : 0<b := by dsimp only [b]; positivity
  have hsep (j) (hj : j∈J) : 1/16≤|(u j).im| := by
    have hl := (mem_filter.mp hj).2
    have h01 : 0≤(u j).re := (by norm_num : (0:ℝ)≤199/200).trans (hbase j)
    have hr : (u j).re≤399/400 := by linarith only [hl,hsmall]
    have hsq := pow_le_pow_left₀ h01 hr 2
    have hnorm := Complex.sq_norm (u j)
    rw [hu,one_pow,Complex.normSq_apply] at hnorm
    by_contra! hv
    have ht := mul_self_lt_mul_self (abs_nonneg (u j).im) hv
    nlinarith only [hsq,hnorm,ht,sq_abs (u j).im]
  let f (j : Bits N) := if j∈J then b/(u j).im else 0
  have hfn : ‖f‖≤ D⁻¹ := by
    apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hD.le)).mpr
    intro j
    by_cases hj : j∈J
    · have hi := hsep j hj
      have hp : 0 < |(u j).im| := (by norm_num : (0:ℝ)<1/16).trans_le hi
      rw [Real.norm_eq_abs,show f j=b/(u j).im from if_pos hj,abs_div,abs_of_pos hb]
      apply (div_le_iff₀ hp).mpr
      have he : b = D⁻¹*(1/16) := by dsimp only [b,D]; rw [_root_.mul_inv_rev]; ring
      rw [he]
      exact mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hD.le)
    · simpa only [f,if_neg hj,norm_zero] using inv_nonneg.mpr hD.le
  have hmass : (4:ℝ)^N*‖f‖^2≤1 := by
    have h4 : (4:ℝ)^N=D^2 := by rw [show (4:ℝ)=2^2 by norm_num,pow_right_comm]
    rw [h4]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg f) hfn 2) (sq_nonneg D)).trans_eq (by
      rw [←mul_pow,mul_inv_cancel₀ hD.ne',one_pow])
  have hunit : diagonal u∈unitary (Reg N) := by
    rw [Matrix.mem_unitaryGroup_iff,star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal]
    ext i j
    by_cases h : i=j
    · subst j
      simp [Complex.mul_conj',hu]
    · simp [h]
  have hb' : b≤4 := by
    change (16*D)⁻¹≤4
    rw [inv_eq_one_div,div_le_iff₀ (by positivity : 0<16*D)]
    linarith only [hD1]
  apply cluster_pulse hN V u hunit J f (1/10) γ b hγ (by linarith only [hsmall]) hb.le hb' hmass
  · intro j
    rw [show 1-(1/10:ℝ)^2/2=199/200 by norm_num]
    exact hbase j
  · intro j hj
    have h : ¬(u j).re < 199/200+γ := fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [show 1-(1/10:ℝ)^2/2=199/200 by norm_num]
    exact le_of_not_gt h
  · intro j hj
    have hr : (u j).im≠0 := abs_pos.mp ((by norm_num : (0:ℝ)<1/16).trans_le (hsep j hj))
    rw [show f j=b/(u j).im from if_pos hj,mul_div_cancel₀ b hr]

#print axioms tenth_arc_gain
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
