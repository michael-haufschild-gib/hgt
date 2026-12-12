import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.LaboratoryTargets.Stability.Trace
import GaloisForLFunctions.HTGeometry.PauliCommutatorReturnTubeLaw

/-! # Relative phase velocity on a Hermitian pencil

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
    (unitaryEvolution_mem_unitary (H.2.add (P.2.smul (IsSelfAdjoint.all x))) t)

private theorem shift_commute (hP : ‖P.val‖ ≤ 1) (hx : 0 ≤ x) :
    ‖relative H P t x * H.val-H.val*relative H P t x‖ ≤ 2*x := by
  let X := x • P.val
  let A := unitaryEvolution H.val t
  let B := unitaryEvolution (H.val+X) t
  have hA := unitaryEvolution_mem_unitary H.2 t
  have hB : B ∈ unitary _ :=
    unitaryEvolution_mem_unitary (H.2.add (P.2.smul (IsSelfAdjoint.all x))) t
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
    unitaryEvolution_mem_unitary (H.2.add (P.2.smul (IsSelfAdjoint.all x))) t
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
