import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.LaboratoryTargets.TracePowers
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.LaboratoryTargets.FieldDerivative
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import GaloisForLFunctions.HTGeometry.PauliCommutatorReturnTubeLaw
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Gaussian
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.NoncontextualDynamics
import GaloisForLFunctions.HTGeometry.PauliOperatorNormSandwich
import GaloisForLFunctions.HTGeometry.PauliCommutatorCoefficient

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
  rw [avg_eq,regTrace,Matrix.trace_one,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat,div_self (pow_ne_zero _ (by norm_num : (2:ℂ)≠0))]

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

/-! ## Relative phase velocity on a Hermitian pencil

The old energy is a fixed weight almost commuting with the new
propagator. Tracelessness of the weight cancels the scalar derivative. -/

namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.LaboratoryTargets.Stability
noncomputable section
open Set Matrix Filter MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator
open SpectralGapMass.Bulk.SparseProbes
variable {N : ℕ}

def relative (H P : selfAdjoint (Mat N)) (t x : ℝ) :=
  star (unitaryEvolution H.val t)*unitaryEvolution (H.val+x • P.val) t

variable (H P : selfAdjoint (Mat N)) (t : ℝ) {x : ℝ}

theorem relative_unitary (x : ℝ) : relative H P t x ∈ unitary _ :=
  (unitary _).mul_mem (Unitary.star_mem (unitaryEvolution_mem_unitary H.2 t))
    (unitaryEvolution_mem_unitary (H.2.add ((IsSelfAdjoint.all x).smul P.2)) t)

private theorem shift_commute (hP : ‖P.val‖ ≤ 1) (hx : 0 ≤ x) :
    ‖relative H P t x * H.val-H.val*relative H P t x‖ ≤ 2*x := by
  let X := x • P.val
  let A := unitaryEvolution H.val t
  let B := unitaryEvolution (H.val+X) t
  have hA := unitaryEvolution_mem_unitary H.2 t
  have hB : B ∈ unitary _ :=
    unitaryEvolution_mem_unitary (H.2.add ((IsSelfAdjoint.all x).smul P.2)) t
  have hc : H.val * star A = star A * H.val := by
    have ha := congrArg star (unitaryEvolution_commutes_generator H.val t)
    rw [star_mul,star_mul,H.2.star_eq] at ha
    exact ha.symm
  have hd : (H.val+X)*B=B*(H.val+X) := unitaryEvolution_commutes_generator _ _
  rw [add_mul,mul_add] at hd
  have he : B*H.val-H.val*B=X*B-B*X := by
    rw [sub_eq_sub_iff_add_eq_add,←hd,add_comm]
  change ‖star A * B * H.val-H.val*(star A * B)‖ ≤ _
  rw [mul_assoc,←mul_assoc H.val,hc,mul_assoc,←mul_sub,he,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hA)]
  apply (norm_sub_le _ _).trans
  rw [CStarRing.norm_mul_mem_unitary _ hB,CStarRing.norm_mem_unitary_mul _ hB,two_mul]
  have hX : ‖X‖ ≤ x := by
    rw [show X=x • P.val from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg hx]
    exact mul_le_of_le_one_right hx hP
  exact add_le_add hX hX

theorem commutator (hP : ‖P.val‖ ≤ 1) (hx : 0 ≤ x) :
    let Y := center (relative H P t x)
    ‖Y*H.val-H.val*Y‖ ≤ 2*x := by
  intro Y
  let V := relative H P t x
  let z := star (avg V)
  have hz : ‖z‖ ≤ 1 := by
    rw [show z=star (avg V) from rfl,norm_star]
    exact (norm_avg _).trans_eq (CStarRing.norm_of_mem_unitary (relative_unitary H P t x))
  have he : Y*H.val-H.val*Y = z • (H.val*V-V*H.val) := by
    change (1-z • V)*H.val-H.val*(1-z • V) = _
    rw [sub_mul,mul_sub,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
    abel
  rw [he,norm_smul,norm_sub_rev]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (shift_commute H P t hP hx)

def tilt (t : ℝ) (w : ℂ) := (t:ℂ)*Complex.I*w

theorem response (hH : avg H.val=0) (hP : ‖P.val‖ ≤ 1)
    (ht : 0 ≤ t) (hx : 0 ≤ x) (hc : scalarClose (relative H P t x)) :
    ∃ Z B : Mat N, HasDerivAt (fun y => center (relative H P t y)) Z x ∧
      Z=(1-center (relative H P t x))*B ∧ ‖Z‖ ≤ 2*t ∧ ‖B‖ ≤ 3*t ∧
      ‖avg (H.val*B)-tilt t (avg (H.val*P.val))‖ ≤ 2*x*t := by
  let J := H.val+x • P.val
  let U := unitaryEvolution J t
  let A := unitaryEvolution H.val t
  have hu : U ∈ unitary _ :=
    unitaryEvolution_mem_unitary (H.2.add ((IsSelfAdjoint.all x).smul P.2)) t
  have ha : A ∈ unitary _ := unitaryEvolution_mem_unitary H.2 t
  obtain ⟨D,hd,hn,hv⟩ := field_derivative_trace H P x t ht
  have hD : ‖D‖ ≤ t := hn.trans (mul_le_of_le_one_right ht hP)
  have hb : ‖star A*D‖ ≤ t := by rw [CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem ha)]; exact hD
  obtain ⟨Z,B,q,hz,he,hh,h₁,h₂⟩ :=
    center_derivative (relative_unitary H P t x) hc (hd.const_mul (star A)) hb
  refine ⟨Z,B,hz,he,h₁,h₂,?_⟩
  let R := star U*D
  have hR : ‖R‖ ≤ t := by
    rw [show R=star U*D from rfl,CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hu)]
    exact hD
  have h₀ : B = -(R+q • (1:Mat N)) := by
    change B = -(star (star A*U)*(star A*D)+q • (1:Mat N)) at hh
    rw [star_mul,star_star,mul_assoc,←mul_assoc A,(Unitary.mem_iff.mp ha).2,one_mul] at hh
    exact hh
  have hh₀ : avg (H.val*B) = -avg (H.val*R) := by
    rw [h₀,mul_neg,mul_add,Matrix.mul_smul,mul_one,map_neg,map_add,map_smul,hH,smul_zero,add_zero]
  have hf : avg (J*R)= -tilt t (avg (J*P.val)) := by
    rw [avg_eq,avg_eq]
    exact (hv J (Commute.refl J)).trans (by unfold tilt; ring)
  have hsx (M : Mat N) : avg (x • M) = x • avg M :=
    map_smul ((avg (N:=N)).restrictScalars ℝ) x M
  have hm : avg (J*R) = avg (H.val*R)+x • avg (P.val*R) := by
    unfold J
    rw [add_mul,Matrix.smul_mul,map_add,hsx]
  have hp : tilt t (avg (J*P.val)) =
      tilt t (avg (H.val*P.val)) + x • tilt t (avg (P.val*P.val)) := by
    unfold J tilt
    rw [add_mul,Matrix.smul_mul,map_add,hsx,Complex.real_smul,Complex.real_smul]
    ring
  have hr : ‖avg (P.val*R)‖ ≤ t :=
    (norm_avg _).trans ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hP).trans hR))
  have hs : ‖tilt t (avg (P.val*P.val))‖ ≤ t := by
    unfold tilt
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
    exact mul_le_of_le_one_right ht ((norm_avg _).trans ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hP).trans hP)))
  have ht' : avg (H.val*B) - tilt t (avg (H.val*P.val)) =
      x • avg (P.val*R)+x • tilt t (avg (P.val*P.val)) := by
    rw [hm,hp] at hf
    rw [hh₀]
    linear_combination -hf
  rw [ht']
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hx,two_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hr hx) (mul_le_mul_of_nonneg_left hs hx)
end

/-! ## Bounded excursion of a propagator inside a scalar tube -/

noncomputable section
open Set Matrix Filter MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator
open SpectralGapMass.Bulk.SparseProbes
variable {N : ℕ}

private theorem integral_bound (F : ℝ → ℂ) (d A b : ℝ) (w : ℂ) (hd : 0 ≤ d)
    (hb : ∀ x ∈ Icc 0 d, ‖F x‖ ≤ b)
    (hv : ∀ x ∈ Icc 0 d, ∃ z, HasDerivAt F z x ∧ ‖z-w‖ ≤ A) :
    d*‖w‖ ≤ 2*b+A*d := by
  let W (x : ℝ) := F x - x • w
  have he (x : ℝ) (hx : x ∈ Icc 0 d) : HasDerivAt W (deriv W x) x ∧ ‖deriv W x‖ ≤ A := by
    obtain ⟨z,hz,hv'⟩ := hv x hx
    have h := hz.sub ((hasDerivAt_id' x).smul_const w)
    rw [one_smul] at h
    change HasDerivAt W (z-w) x at h
    rw [h.deriv]
    exact ⟨h,hv'⟩
  have hw := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x hx => (he x hx).1.hasDerivWithinAt)
    (fun x hx => (he x (Ico_subset_Icc_self hx)).2) d ⟨hd,le_rfl⟩
  have h : d • w = (F d-F 0)-(W d-W 0) := by unfold W; rw [zero_smul]; abel
  rw [sub_zero] at hw
  rw [←abs_of_nonneg hd,←Real.norm_eq_abs,←norm_smul,h,Real.norm_eq_abs,abs_of_nonneg hd,
    two_mul]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (hb d ⟨hd,le_rfl⟩) (hb 0 ⟨le_rfl,hd⟩))) hw)

/-- Staying projectively close throughout a field interval limits
the Hilbert–Schmidt overlap of the original energy with the field. -/
theorem excursion (H P : selfAdjoint (Mat N)) (hH : avg H.val = 0)
    (hP : ‖P.val‖ ≤ 1) {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hc : ∀ x ∈ Icc 0 d, scalarClose (relative H P t x)) (m : ℕ) :
    d*t*‖avg (H.val*P.val)‖ ≤ 2*‖H.val‖+
      (4*(m:ℝ)^2*d + 3*‖H.val‖*(1/2:ℝ)^m + 2*d)*(d*t) := by
  let Y := fun x => center (relative H P t x)
  let F := fun x => reading H.val (Y x) m
  let A := 4*(m:ℝ)^2*d + 3*‖H.val‖*(1/2:ℝ)^m + 2*d
  let w := tilt t (avg (H.val*P.val))
  have hY (x : ℝ) (hx : x ∈ Icc 0 d) : ‖Y x‖ ≤ 1/2 :=
    (centered (relative_unitary H P t x) (hc x hx)).2
  have hF (x : ℝ) (hx : x ∈ Icc 0 d) : ‖F x‖ ≤ ‖H.val‖ := bounded _ _ (hY x hx) _
  have h := integral_bound F d (A*t) ‖H.val‖ w hd hF
  have hw : ‖w‖ = t * ‖avg (H.val*P.val)‖ := by
    unfold w tilt
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  rw [mul_assoc d t,←hw,show A*(d*t)=A*t*d by ring]
  apply h
  intro x hx
  obtain ⟨Z,B,hz,he,hZ,hB,ha⟩ := response H P t hH hP ht hx.1 (hc x hx)
  refine ⟨_,reading_deriv hz H.val m,?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (avg (H.val*B)) _).trans
  apply (add_le_add (residual H.val (Y x) Z B (hY x hx) he m) ha).trans
  have h₁ : ‖Y x * H.val - H.val * Y x‖ ≤ 2*d :=
    (commutator H P t hP hx.1).trans (mul_le_mul_of_nonneg_left hx.2 (by norm_num))
  have h₂ : 2*x*t ≤ 2*d*t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2 (by norm_num)) ht
  apply (add_le_add (add_le_add (mul_le_mul
    (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)) hZ (norm_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left hB (by positivity))) h₂).trans_eq
  unfold A
  ring
end

/-! ## A field displacement forcing macroscopic operator motion -/

noncomputable section
open Set Matrix Filter MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator
open SpectralGapMass.Bulk.SparseProbes
variable {N : ℕ}

def reach (N : ℕ) (t : ℝ) := (N:ℝ)^3/t

/-- A trace overlap of order N⁻² forces motion beyond a fixed
projective quarter within N³/t. No eigenvalue gaps are used. -/
theorem moves (H P : selfAdjoint (Mat N)) (hH : avg H.val = 0) (hP : ‖P.val‖ ≤ 1)
    {C t : ℝ} (hc : 1 ≤ C) (hn : ‖H.val‖ ≤ C*N)
    (hp : 16*C/(N:ℝ)^2 ≤ ‖avg (H.val*P.val)‖) (hk : 1 ≤ (N:ℝ))
    (he : (N:ℝ)^3 ≤ 2^N) (ht : (N:ℝ)^8 ≤ t) :
    ∃ x ∈ Icc (0:ℝ) (reach N t), ¬scalarClose (relative H P t x) := by
  have hN := zero_lt_one.trans_le hk
  have hT : 0 < t := lt_of_lt_of_le (by positivity) ht
  let d := reach N t
  have hd : 0 < d := by unfold d reach; positivity
  have hdt : d*t=(N:ℝ)^3 := div_mul_cancel₀ _ hT.ne'
  by_contra! h
  have hv := excursion H P hH hP hd.le hT.le h N
  rw [hdt] at hv
  have h₀ : (N:ℝ)^3* (16*C/(N:ℝ)^2) ≤ (N:ℝ)^3*‖avg (H.val*P.val)‖ :=
    mul_le_mul_of_nonneg_left hp (by positivity)
  rw [show (N:ℝ)^3*(16*C/(N:ℝ)^2)=16*C*N by field_simp] at h₀
  have hl : d*(N:ℝ)^2*(N:ℝ)^3 ≤ 1 := by
    unfold d reach
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_one hT]
    exact (show (N:ℝ)^3*(N:ℝ)^2*(N:ℝ)^3=(N:ℝ)^8 by ring).trans_le ht
  have hl' : d*(N:ℝ)^3 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hd.le
      (one_le_pow₀ hk)) (by positivity)).trans hl
  have hj : (1/2:ℝ)^N*(N:ℝ)^3 ≤ 1 := by
    rw [one_div,inv_pow,inv_mul_eq_div,div_le_one (by positivity)]
    exact he
  have hb := mul_le_of_le_one_right (norm_nonneg H.val) hj
  linarith only [hv,h₀,hn,hl,hl',hb,one_le_mul_of_one_le_of_one_le hc hk]

private theorem same {A B C : Mat N} (ha : A ∈ unitary _)
    {z w : ℂ} (hz : ‖z‖=1) (hw : ‖w‖=1)
    (h₀ : ‖A-z • C‖ ≤ 1/10) (h₁ : ‖B-w • C‖ ≤ 3/20) :
    scalarClose (star A*B) := by
  have hn : ‖w/z‖=1 := by rw [norm_div,hz,hw,div_one]
  refine ⟨w/z,hn,?_⟩
  have he : (w/z) • (z • C)=w • C := by
    rw [smul_smul,div_mul_cancel₀ _ (ne_zero_of_norm_ne_zero (hz.trans_ne one_ne_zero))]
  have hh : star A*B-(w/z) • (1 : Mat N)=star A*(B-(w/z) • A) := by
    rw [mul_sub,Matrix.mul_smul,(Unitary.mem_iff.mp ha).1]
  rw [hh,CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem ha)]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (w • C) _).trans
  have hu : ‖w • C-(w/z) • A‖ ≤ 1/10 := by
    rw [←he,←smul_sub,norm_smul,hn,one_mul,norm_sub_rev]
    exact h₀
  linarith only [h₁,hu]

theorem loses (H P : selfAdjoint (Mat N)) (hH : avg H.val = 0) (hP : ‖P.val‖ ≤ 1)
    {C t : ℝ} (hc : 1 ≤ C) (hn : ‖H.val‖ ≤ C*N)
    (hp : 16*C/(N:ℝ)^2 ≤ ‖avg (H.val*P.val)‖) (hk : 1 ≤ (N:ℝ))
    (he : (N:ℝ)^3 ≤ 2^N) (ht : (N:ℝ)^8 ≤ t) :
    ∃ x ∈ Icc (0:ℝ) (reach N t), ∀ V : Mat N, ∀ z : ℂ, ‖z‖=1 →
      ‖unitaryEvolution H.val t-z • V‖ ≤ 1/10 → ∀ w : ℂ, ‖w‖=1 →
      3/20 < ‖unitaryEvolution (H.val+x • P.val) t-w • V‖ := by
  obtain ⟨x,hx,hm⟩ := moves H P hH hP hc hn hp hk he ht
  refine ⟨x,hx,?_⟩
  intro V z hz hv w hw
  exact lt_of_not_ge fun h => hm (same (unitaryEvolution_mem_unitary H.2 t) hz hw hv h)
end

#print axioms response
#print axioms excursion
#print axioms moves
#print axioms loses
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.LaboratoryTargets.Stability

/-! ## A simultaneous floor on the couplings along one infinite chain

Each new row is tested once at its own inverse-square scale. The
finitely many older rows also exceed the shrinking floor eventually. -/

namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.LaboratoryTargets.Stability
noncomputable section
open Set MeasureTheory Filter
open SpectralJets.MomentResponse.FiniteDates SpectralJets.MomentResponse.LinearSections.Retimed

private def coordinate (k i : ℕ) (d : PathPauliDirections) : PathLabel (k+1) :=
  match d with
  | .inl a => .inl (⟨min k i, by omega⟩,a)
  | .inr ab => .inr (⟨min k i, by omega⟩,ab)

private theorem coordinate_price {n : ℕ} (j : PathLabel n) {δ : ℝ} (hd : 0 ≤ δ) :
    (fieldLaw n).real {x | |x j| < δ} ≤ δ := by
  classical
  let A : Coeff n := fun l => if j=l then 1 else 0
  have he : A j=1 := if_pos rfl
  have h := affine_price A 0 j hd (by rw [he]; norm_num)
    (show δ ≤ δ*|A j| by rw [he,abs_one,mul_one])
  simpa only [A,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq,Finset.mem_univ,if_true,zero_add] using h

private theorem rows {C : ℝ} (hc : 0 ≤ C) (i : ℕ → ℕ) (d : PathPauliDirections) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      C/((k+3:ℕ):ℝ)^2 ≤ |ω (min k (i k),d)| := by
  let A k := {x : Coeff (k+1) | |x (coordinate k (i k) d)| < C/((k+3:ℕ):ℝ)^2}
  have hp : ∀ k, (fieldLaw (k+1)).real (A k) ≤ C*(1/((k+3:ℕ):ℝ)^2) := by
    intro k
    rw [←mul_div_assoc,mul_one]
    exact coordinate_price _ (by positivity)
  filter_upwards [prefix_exclusion A C (Eventually.of_forall hp)] with ω h
  filter_upwards [h] with k hk
  apply le_of_not_gt
  cases d <;> exact hk

theorem all_coefficients {C : ℝ} (hc : 0 ≤ C) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ∀ j : PathLabel n,
      C/((n+2:ℕ):ℝ)^2 ≤ |pathPauliDisorderShell ω n j| := by
  have hp : 0 ≤ 4*C := by positivity
  filter_upwards [ae_all_iff.mpr (rows hp id),
    ae_all_iff.mpr (fun i : ℕ => ae_all_iff.mpr (rows hp (fun _ => i)))] with ω h h'
  obtain ⟨M,hM⟩ := eventually_atTop.mp (eventually_all.mpr h)
  have hs : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range M, ∀ d,
      4*C/((n+3:ℕ):ℝ)^2 ≤ |ω (min n i,d)| :=
    (eventually_all_finset _).mpr fun i _ => eventually_all.mpr (h' i)
  filter_upwards [hs,eventually_ge_atTop M] with n hn hm j
  have hrow (i : ℕ) (hi : i < n+2) (d : PathPauliDirections) :
      C/((n+2:ℕ):ℝ)^2 ≤ |ω (i,d)| := by
    have ha (k : ℕ) (hkn : k < n+2) : C/((n+2:ℕ):ℝ)^2 ≤ 4*C/((k+3:ℕ):ℝ)^2 := by
      have hb : ((k+3:ℕ):ℝ) ≤ 2*((n+2:ℕ):ℝ) := by exact_mod_cast (by omega : k+3 ≤ 2*(n+2))
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 2) hc).trans_eq
        (by ring)
    by_cases hmi : M ≤ i
    · have hv := hM i hmi d
      simpa only [id,min_self] using (ha i hi).trans hv
    have hv := hn i (Finset.mem_range.mpr (by omega)) d
    rw [min_eq_right (by omega : i ≤ n)] at hv
    exact (ha n (by omega)).trans hv
  rcases j with ⟨i,a⟩ | ⟨i,ab⟩
  · exact hrow i i.isLt (.inl a)
  exact hrow i (by omega) (.inr ab)
end

/-! ## Sensitivity of the same circuit at every sufficiently late date

A single static displacement on any chosen site or bond separates
the new endpoint from every old fit, even allowing a fresh global
phase and a larger error. The origin and date may be selected
after seeing the whole unperturbed chain. -/

noncomputable section
open Set Matrix Filter MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator
open SpectralGapMass.Bulk.SparseProbes
variable {N : ℕ}
variable {n : ℕ}

def pulse (j : PathLabel n) (a : ℝ) : selfAdjoint (Mat (n+2)) :=
  ⟨a • finitePauliMatrix (pathWord j),
    (IsSelfAdjoint.all a).smul (show IsSelfAdjoint (finitePauliMatrix (pathWord j)) from
      finitePauliMatrix_isHermitian _)⟩

private theorem overlap (u : PathShell n) (j : PathLabel n) :
    avg (pathHamiltonian u * finitePauliMatrix (pathWord j)) = ((u j:ℝ):ℂ) := by
  classical
  rw [avg_eq,regTrace,pathHamiltonian_eq_sum,Matrix.sum_mul,Matrix.trace_sum,
    Finset.sum_eq_single j]
  · rw [Matrix.smul_mul,Matrix.trace_smul,trace_pauli_mul,if_pos rfl,Fintype.card_fin,
      smul_eq_mul,mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num : (2:ℂ)≠0))]
  · intro i _ h
    rw [Matrix.smul_mul,Matrix.trace_smul,trace_pauli_mul,if_neg (pathWord_injective.ne h),
      smul_zero]
  exact fun h => (h (Finset.mem_univ _)).elim

private theorem signed (u : PathShell n) (j : PathLabel n) {a : ℝ} (ha : |a|=1) :
    ‖(pulse j a).val‖=1 ∧ ‖avg (pathHamiltonian u * (pulse j a).val)‖=|u j| := by
  have hs (M : Mat (n+2)) : avg (a • M) = a • avg M :=
    map_smul ((avg (N:=n+2)).restrictScalars ℝ) a M
  change ‖a • finitePauliMatrix (pathWord j)‖=1 ∧
    ‖avg (pathHamiltonian u * (a • finitePauliMatrix (pathWord j)))‖=_
  rw [norm_smul,Real.norm_eq_abs,ha,one_mul,norm_finitePauliMatrix,Matrix.mul_smul,hs,
    overlap,norm_smul,Real.norm_eq_abs,ha,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact ⟨rfl,rfl⟩

/-- Almost surely on one chain the same conclusion holds at all
t ≥ K⁸, for both signs of every one of the 12K−9 coefficients.
The displacement, of size at most K³/t, is common to every fit. -/
theorem gaussian_sensitivity :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K := n+2
      let H := pathHamiltonian (pathPauliDisorderShell ω n)
      ∀ j : PathLabel n, ∀ a : ℝ, |a|=1 →
      ∀ t ≥ (K:ℝ)^8, ∃ x ∈ Icc (0:ℝ) ((K:ℝ)^3/t),
        ∀ V : Mat K, ∀ z : ℂ, ‖z‖=1 → ‖unitaryEvolution H t-z • V‖ ≤ 1/10 →
        ∀ w : ℂ, ‖w‖=1 →
          3/20 < ‖unitaryEvolution (H+(x*a) • finitePauliMatrix (pathWord j)) t-w • V‖ := by
  obtain ⟨L,hL,h⟩ := gaussian_ae_pathHamiltonian_linear_norm_bound
  let C := 1+L
  have hc : 1 ≤ C := le_add_of_nonneg_right hL.le
  have he : ∀ᶠ n : ℕ in atTop, ((n+2:ℕ):ℝ)^3 ≤ 2^(n+2) := by
    have ht := (tendsto_pow_const_div_const_pow_of_one_lt 3
      (by norm_num : (1:ℝ) < 2)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
    filter_upwards [(tendsto_add_atTop_nat 2).eventually ht] with n hn
    exact ((div_lt_one (by positivity : (0:ℝ) < 2^(n+2))).mp hn).le
  filter_upwards [all_coefficients (C:=16*C) (by positivity),h] with ω hp hn
  filter_upwards [hp,hn,he] with n h₀ h₁ h₂ K H j a ha t ht
  let u := pathPauliDisorderShell ω n
  let J : selfAdjoint (Mat K) := ⟨H,isSelfAdjoint_pathHamiltonian u⟩
  have hz : avg H=0 := by rw [avg_eq,regTrace,trace_pathHamiltonian_zero,zero_div]
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast (by unfold K; omega : 1 ≤ K)
  obtain ⟨hs,hr⟩ := signed u j ha
  obtain ⟨x,hx,hv⟩ := loses J (pulse j a) hz hs.le hc
    (h₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Nat.cast_nonneg _)))
    ((h₀ j).trans_eq hr.symm) hk h₂ ht
  refine ⟨x,hx,?_⟩
  rw [mul_smul]
  exact hv
end

#print axioms all_coefficients
#print axioms gaussian_sensitivity
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.LaboratoryTargets.Stability
