import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.LaboratoryTargets.TraceResponse

/-! # Weighted cyclic differentiation of noncommutative powers -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.LaboratoryTargets
open SpectralGapMass.Bulk.SparseProbes
noncomputable section

private abbrev M (N : ℕ) := Matrix (Fin N→Bool) (Fin N→Bool) ℂ

/-- The directional derivative of a power, retaining the order of factors. -/
def powerResponse {N : ℕ} (Y Z : M N) : ℕ→M N
  | 0 => 0
  | n+1 => powerResponse Y Z n * Y + Y^n*Z

theorem hasDerivAt_power {N : ℕ} {Y : ℝ→M N} {Z : M N} {x : ℝ}
    (h : HasDerivAt Y Z x) (n : ℕ) :
    HasDerivAt (fun s => Y s^n) (powerResponse (Y x) Z n) x := by
  induction n with
  | zero => simpa only [pow_zero,powerResponse] using (hasDerivAt_const x (1:M N))
  | succ n ih => simpa only [pow_succ,powerResponse,Pi.mul_apply] using ih.mul h

private theorem response_norm {N : ℕ} (Y Z : M N) (hY : ‖Y‖≤1) (n : ℕ) :
    ‖powerResponse Y Z n‖≤n*‖Z‖ := by
  induction n with
  | zero => simp [powerResponse]
  | succ n ih =>
    have hp := (norm_pow_le Y n).trans (pow_le_one₀ (norm_nonneg _) hY)
    have h₁ := (norm_mul_le (powerResponse Y Z n) Y).trans (mul_le_of_le_one_right (norm_nonneg _) hY)
    have h₂ := (norm_mul_le (Y^n) Z).trans (mul_le_of_le_one_left (norm_nonneg _) hp)
    exact (norm_add_le _ _).trans ((add_le_add (h₁.trans ih) h₂).trans_eq (by push_cast; ring))

private theorem tr_add {N : ℕ} (A B : M N) : regTrace (A+B)=regTrace A+regTrace B := by
  simp only [regTrace,trace_add,add_div]

private theorem tr_cycle {N : ℕ} (A B : M N) : regTrace (A*B)=regTrace (B*A) := by
  rw [regTrace,trace_mul_comm,regTrace]

/-- The error in treating a weighted trace derivative as cyclic costs
only the commutator of its weight with the base matrix. -/
theorem weighted_power_response {N : ℕ} (Y Z : M N) (hY : ‖Y‖≤1) (n : ℕ) (R : M N) :
    ‖regTrace (R*powerResponse Y Z (n+1))-(n+1:ℕ) • regTrace (R*Y^n*Z)‖ ≤
      (n:ℝ)^2*‖Y*R-R*Y‖*‖Z‖ := by
  induction n generalizing R with
  | zero => simp [powerResponse]
  | succ n ih =>
    let S := Y*R-R*Y
    let D := powerResponse Y Z (n+1)
    have hrewrite : regTrace (R*powerResponse Y Z (n+1+1)) =
        regTrace (S*D)+regTrace ((R*Y)*D)+regTrace (R*Y^(n+1)*Z) := by
      change regTrace (R*(D*Y+Y^(n+1)*Z))=_
      rw [mul_add,←mul_assoc R D,tr_add,tr_cycle (R*D) Y,←mul_assoc Y R,
        show Y*R=S+R*Y from (sub_add_cancel ..).symm,add_mul,tr_add,mul_assoc R (Y^(n+1))]
    have he : R*Y*Y^n*Z=R*Y^(n+1)*Z := by rw [mul_assoc R Y,←pow_succ']
    have herr := ih (R*Y)
    rw [he,show Y*(R*Y)-(R*Y)*Y=S*Y by dsimp only [S]; noncomm_ring] at herr
    have hS := (norm_mul_le S Y).trans (mul_le_of_le_one_right (norm_nonneg _) hY)
    have hp := response_norm Y Z hY (n+1)
    have hD := (norm_regTrace_le (S*D)).trans ((norm_mul_le S D).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg S)))
    rw [hrewrite,succ_nsmul]
    have heq (a b c d : ℂ) : a+b+c-(d+c)=a+(b-d) := by abel
    rw [heq]
    apply (norm_add_le _ _).trans
    apply (add_le_add hD (herr.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hS (sq_nonneg _)) (norm_nonneg _)))).trans
    change ‖S‖*((n+1:ℕ)*‖Z‖)+(n:ℝ)^2*‖S‖*‖Z‖≤((n+1:ℕ):ℝ)^2*‖S‖*‖Z‖
    push_cast
    nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg S)) (norm_nonneg Z)]

#print axioms weighted_power_response
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.LaboratoryTargets
