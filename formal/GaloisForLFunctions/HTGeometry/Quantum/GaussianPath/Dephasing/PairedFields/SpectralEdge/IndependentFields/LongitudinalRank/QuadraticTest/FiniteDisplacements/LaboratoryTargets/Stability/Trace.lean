import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.LaboratoryTargets.TracePowers
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.LaboratoryTargets.FieldDerivative
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue

/-! # The normalized trace as a field readout -/

namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.LaboratoryTargets.Stability
noncomputable section
open Set Matrix Filter MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator
open SpectralGapMass.Bulk.SparseProbes
abbrev Mat (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
variable {N : ℕ}

def avg : Mat N →L[ℂ] ℂ :=
  (1/(2:ℂ)^N) • (Matrix.traceLinearMap (Fin N → Bool) ℂ ℂ).toContinuousLinearMap

theorem avg_eq (A : Mat N) : avg A = regTrace A := by
  change 1/(2:ℂ)^N*A.trace = A.trace/(2:ℂ)^N
  ring

theorem norm_avg (A : Mat N) : ‖avg A‖ ≤ ‖A‖ := by
  rw [avg_eq]
  exact norm_regTrace_le A

theorem avg_one : avg (1 : Mat N)=1 := by
  rw [avg_eq,regTrace,trace_one,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat,div_self (by positivity)]

theorem derivative {Y : ℝ → Mat N} {Z : Mat N} {x : ℝ} (h : HasDerivAt Y Z x) :
    HasDerivAt (fun s => avg (Y s)) (avg Z) x :=
  ((avg (N:=N)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x h

theorem cyclic {Y Z : Mat N} (hY : ‖Y‖ ≤ 1) (j : ℕ) (J : Mat N) :
    ‖avg (J*powerResponse Y Z (j+1))/((j:ℂ)+1)-avg (J*Y^j*Z)‖ ≤
      (j:ℝ)*‖Y*J-J*Y‖*‖Z‖ := by
  have h := weighted_power_response Y Z hY j J
  rw [←avg_eq,←avg_eq,nsmul_eq_mul,Nat.cast_succ] at h
  have hp : 0 < (j:ℝ)+1 := by positivity
  have hn : ‖(j:ℂ)+1‖ = (j:ℝ)+1 := by
    rw [←Nat.cast_succ,Complex.norm_natCast,Nat.cast_succ]
  rw [div_sub' (by exact ne_zero_of_norm_ne_zero (hn.trans_ne hp.ne')),
    norm_div,hn,div_le_iff₀ hp]
  apply h.trans
  have h₀ := mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (norm_nonneg (Y*J-J*Y))) (norm_nonneg Z)
  linarith only [h₀]
end

/-! ## Centering a unitary curve without choosing a branch of phase -/

noncomputable section
open Set Matrix Filter MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator
open SpectralGapMass.Bulk.SparseProbes
variable {N : ℕ}

def scalarClose (V : Mat N) := ∃ z : ℂ, ‖z‖ = 1 ∧ ‖V-z • (1 : Mat N)‖ ≤ 1/4

def center (V : Mat N) := 1-star (avg V) • V

theorem centered {V : Mat N} (hu : V ∈ unitary _) (h : scalarClose V) :
    3/4 ≤ ‖avg V‖ ∧ ‖center V‖ ≤ 1/2 := by
  obtain ⟨z,hz,he⟩ := h
  have hv := (norm_avg _).trans he
  rw [map_sub,map_smul,avg_one,smul_eq_mul,mul_one] at hv
  have hn := CStarRing.norm_of_mem_unitary hu
  have hi : star z • (z • (1 : Mat N)) = 1 := by
    rw [smul_smul,Complex.star_def,Complex.conj_mul',hz,Complex.ofReal_one,one_pow,one_smul]
  have h₁ : ‖1-star z • V‖ ≤ 1/4 := by
    rw [norm_sub_rev,←hi,←smul_sub,norm_smul,norm_star,hz,one_mul]
    exact he
  have h₂ : ‖star z • V-star (avg V) • V‖ ≤ 1/4 := by
    rw [←sub_smul,←star_sub,norm_smul,norm_star,hn,mul_one,norm_sub_rev]
    exact hv
  constructor
  · have h₀ := norm_sub_norm_le z (avg V)
    rw [hz,norm_sub_rev] at h₀
    linarith only [h₀,hv]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (star z • V) _).trans
    ((add_le_add h₁ h₂).trans (by norm_num))

/-- Scalar and operator derivatives stay paired. No derivative of the
chosen circuit phase enters this identity. -/
theorem center_derivative {V : ℝ → Mat N} {D : Mat N} {x : ℝ} {t : ℝ}
    (hv : V x ∈ unitary _) (hc : scalarClose (V x))
    (hd : HasDerivAt V D x) (hb : ‖D‖ ≤ t) :
    ∃ (Z B : Mat N) (q : ℂ),
      HasDerivAt (fun s => center (V s)) Z x ∧ Z = (1-center (V x))*B ∧
      B = -(star (V x)*D+q • (1 : Mat N)) ∧ ‖Z‖ ≤ 2*t ∧ ‖B‖ ≤ 3*t := by
  let z := star (avg (V x))
  let w := star (avg D)
  have hz : 3/4 ≤ ‖z‖ := by rw [show z=star _ from rfl,norm_star]; exact (centered hv hc).1
  have hn := CStarRing.norm_of_mem_unitary hv
  have hz' : ‖z‖ ≤ 1 := by
    rw [show z=star _ from rfl,norm_star]
    exact (norm_avg _).trans_eq hn
  have hw : ‖w‖ ≤ t := by
    rw [show w=star _ from rfl,norm_star]
    exact (norm_avg _).trans hb
  have hp : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz
  have ht := (norm_nonneg D).trans hb
  have hq : ‖w/z‖ ≤ 2*t := by
    rw [norm_div,div_le_iff₀ hp]
    linarith only [hw,ht,mul_le_mul_of_nonneg_left hz ht]
  refine ⟨-(z • D + w • V x),-(star (V x)*D+(w/z) • (1:Mat N)),w/z,
    ((derivative hd).star.smul hd).const_sub 1,?_,rfl,?_,?_⟩
  · rw [center,sub_sub_cancel,mul_neg,mul_add,←mul_assoc,Matrix.smul_mul,
      (Unitary.mem_iff.mp hv).2,Matrix.smul_mul,one_mul,Matrix.mul_smul,mul_one,smul_smul,
      div_mul_cancel₀ w (ne_zero_of_norm_ne_zero hp.ne')]
  · rw [norm_neg]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,hn,mul_one,two_mul]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hz').trans hb) hw
  rw [norm_neg]
  apply (norm_add_le _ _).trans
  rw [CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hv),norm_smul,norm_one,mul_one]
  linarith only [hb,hq]
end

/-! ## A bounded primitive for a weighted phase velocity

For Y = 1 − W the logarithmic series is truncated at order m.
Cyclicity of the trace leaves a commutator error, and the leading
part telescopes to the left logarithmic derivative. -/

noncomputable section
open Set Matrix Filter MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator
open SpectralGapMass.Bulk.SparseProbes
variable {N : ℕ}

def reading (J Y : Mat N) (m : ℕ) :=
  ∑ j ∈ Finset.range m, avg (J*Y^(j+1))/((j:ℂ)+1)

def velocity (J Y Z : Mat N) (m : ℕ) :=
  ∑ j ∈ Finset.range m, avg (J*powerResponse Y Z (j+1))/((j:ℂ)+1)

theorem reading_deriv {Y : ℝ → Mat N} {Z : Mat N} {x : ℝ} (h : HasDerivAt Y Z x)
    (J : Mat N) (m : ℕ) :
    HasDerivAt (fun s => reading J (Y s) m) (velocity J (Y x) Z m) x := by
  unfold reading velocity
  apply HasDerivAt.fun_sum
  intro j _
  exact (derivative ((hasDerivAt_power h (j+1)).const_mul J)).div_const _

theorem bounded (J Y : Mat N) (hY : ‖Y‖ ≤ 1/2) (m : ℕ) : ‖reading J Y m‖ ≤ ‖J‖ := by
  suffices ‖reading J Y m‖ ≤ ‖J‖*(1-(1/2:ℝ)^m) from
    this.trans (mul_le_of_le_one_right (norm_nonneg _) (sub_le_self _ (by positivity)))
  induction m with
  | zero => simp [reading]
  | succ m ih =>
    have hp : ‖(m:ℂ)+1‖ = (m:ℝ)+1 := by
      rw [←Nat.cast_succ,Complex.norm_natCast,Nat.cast_succ]
    have ha : ‖avg (J*Y^(m+1))/((m:ℂ)+1)‖ ≤ ‖J‖*(1/2:ℝ)^(m+1) := by
      rw [norm_div,hp]
      apply (div_le_self (norm_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans
      apply (norm_avg _).trans
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hY _)) (norm_nonneg _))
    rw [reading,Finset.sum_range_succ]
    exact (norm_add_le _ _).trans ((add_le_add ih ha).trans_eq (by rw [pow_succ]; ring))

private theorem collapse (J Y B : Mat N) (m : ℕ) :
    ∑ j ∈ Finset.range m, avg (J*Y^j*((1-Y)*B)) = avg (J*B)-avg (J*Y^m*B) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : J*Y^m*((1-Y)*B) = J*Y^m*B-J*Y^(m+1)*B := by
      rw [←mul_assoc,mul_sub,mul_one,sub_mul,mul_assoc J (Y^m) Y,pow_succ]
    rw [Finset.sum_range_succ,ih,h,map_sub]
    abel

theorem residual (J Y Z B : Mat N) (hY : ‖Y‖ ≤ 1/2) (hz : Z = (1-Y)*B) (m : ℕ) :
    ‖velocity J Y Z m-avg (J*B)‖ ≤
      (m:ℝ)^2*‖Y*J-J*Y‖*‖Z‖ + ‖J‖*(1/2:ℝ)^m*‖B‖ := by
  let S := ∑ j ∈ Finset.range m, avg (J*Y^j*Z)
  apply (norm_sub_le_norm_sub_add_norm_sub _ S _).trans
  apply add_le_add
  · unfold velocity S
    rw [←Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    have h (j : ℕ) (hj : j ∈ Finset.range m) :
        ‖avg (J*powerResponse Y Z (j+1))/((j:ℂ)+1)-avg (J*Y^j*Z)‖ ≤
        (m:ℝ)*‖Y*J-J*Y‖*‖Z‖ := by
      apply (cyclic (Z:=Z) (hY.trans (by norm_num)) j J).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.mem_range.mp hj).le) (norm_nonneg _)) (norm_nonneg _)
    apply (Finset.sum_le_sum h).trans_eq
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    ring
  · unfold S
    rw [hz,collapse,sub_right_comm,sub_self,zero_sub,norm_neg]
    apply (norm_avg _).trans
    apply (norm_mul_le _ _).trans
    exact mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hY _)) (norm_nonneg _)))
      (norm_nonneg _)
end

#print axioms cyclic
#print axioms centered
#print axioms center_derivative
#print axioms reading_deriv
#print axioms residual
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.LaboratoryTargets.Stability
