import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.LevelCurves.Band
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.LevelCurves.Rays

/-! # Variation of all gaps and all eigenline probes

Only transversal parameter values are charged. At a prescribed
height they inject into one intersection of two plane curves,
including when several crossings happen at the same parameter. -/

namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LevelCurves
noncomputable section
open Matrix Finset MeasureTheory Filter Topology
open scoped ENNReal
variable {I : Type} [Fintype I] [DecidableEq I]
variable {H : ℝ → SA I} {a b : ℝ → ℝ} {t : ℝ}
variable {J : Type} [Fintype J] {A : J → ℝ → ℝ} {S : Set ℝ}

def limit (I : Type) [Fintype I] := (Fintype.card I + Fintype.card I + 1)^2
def gap (A : J → ℝ → ℝ) (p : J × J) (u : ℝ) := A p.2 u - A p.1 u

private theorem moving {U : Set ℝ} {g : ℝ → ℝ} {b t : ℝ}
    (ht : t ∈ marked U b g) (ha : AnalyticAt ℝ g t) : deriv g t ≠ 0 := by
  rw [←sample_eq ha.differentiableAt.hasDerivAt]
  exact abs_pos.mp ht.2

omit [Fintype J] in
private theorem gap_inj {L : Type} {c : ℝ} {p : L → J × J} {t : L → ℝ}
    (hin : ∀ u ∈ S, Function.Injective (fun i => A i u))
    (hi : Function.Injective (fun j => (p j,t j))) (hS : ∀ j, t j ∈ S)
    (he : ∀ j, gap A (p j) (t j) = c) :
    Function.Injective (fun j => (t j,A (p j).1 (t j))) := by
  intro j k hjk
  obtain ⟨h,h₁⟩ := Prod.mk.inj hjk
  have h₂ := (he j).trans (he k).symm
  unfold gap at h₂
  rw [←h] at h₁ h₂
  rw [←h₁] at h₂
  exact hi (Prod.ext (Prod.ext (hin _ (hS j) h₁)
    (hin _ (hS j) (sub_left_inj.mp h₂))) h)

omit [Fintype J] in
private theorem moving_gap (hp : Pencil fun u => (H u).val)
    (p : J × J) {b c : ℝ} (ht : t ∈ marked S b (gap A p))
    (h₁ : Root H (A p.1) t) (h₂ : Root H (A p.2) t) (he : gap A p t = c) :
    Transverse (curve H) (fun u e => curve H u (e+c)) t (A p.1 t) := by
  apply gap_cross hp h₁ h₂ he
  have hd : HasDerivAt (gap A p) (deriv (A p.2) t - deriv (A p.1) t) t :=
    h₂.1.differentiableAt.hasDerivAt.fun_sub h₁.1.differentiableAt.hasDerivAt
  rw [←sample_eq hd]
  exact abs_pos.mp ht.2

theorem gap_integral (hp : Pencil fun u => (H u).val) (hs : MeasurableSet S)
    (ha : ∀ i, ∀ t ∈ S, Root H (A i) t)
    (hin : ∀ t ∈ S, Function.Injective (fun i => A i t))
    (hm : ∀ i, Measurable (A i)) (b : ℝ) :
    (∫⁻ t, ENNReal.ofReal (∑ p, expense (· + ·) S b (gap A p) t)) ≤
      (limit I:ℝ≥0∞) * ENNReal.ofReal (2*b) := by
  have han (p : J × J) (t) (ht : t ∈ S) : AnalyticAt ℝ (gap A p) t :=
    (ha p.2 t ht).1.fun_sub (ha p.1 t ht).1
  refine cost (f:=gap A) (N:=limit I) hs (fun p => (hm p.2).sub (hm p.1)) han ?_
  intro c L _ p t hi ht he
  have hS (j) : t j ∈ S := (ht j).1.1
  exact intersections hp.secular (hp.graph c) t (fun j => A (p j).1 (t j))
    (gap_inj hin hi hS he)
    (fun j => moving_gap hp (p j) (ht j) (ha _ _ (hS j)) (ha _ _ (hS j)) (he j))

theorem probe_integral (hp : Pencil fun u => (H u).val) (hs : MeasurableSet S)
    (ha : ∀ i, ∀ t ∈ S, Root H (A i) t)
    (hin : ∀ t ∈ S, Function.Injective (fun i => A i t))
    (Z : Finset ℕ) (hm : ∀ i, Measurable (reading H (A i) Z)) (b : ℝ) :
    (∫⁻ t, ENNReal.ofReal (∑ i, expense (· + ·) S b (reading H (A i) Z) t)) ≤
      (limit I:ℝ≥0∞) * ENNReal.ofReal (2*b) := by
  have han (i : J) (t) (ht : t ∈ S) := (ha i t ht).reading_analytic hp Z
  apply cost hs hm han
  intro c L _ p t hi ht he
  have hS (j) : t j ∈ S := (ht j).1.1
  apply intersections hp.secular (test_plane hp Z c) t (fun j => A (p j) (t j))
  · intro j k hjk
    obtain ⟨h,h₁⟩ := Prod.mk.inj hjk
    rw [←h] at h₁
    exact hi (Prod.ext (hin _ (hS j) h₁) h)
  intro j
  exact test_cross hp (ha _ _ (hS j)) Z c (he j) (moving (ht j) (han _ _ (hS j)))
end

/-! ## Euclidean size of projector velocities

The real and imaginary parts give the Hilbert–Schmidt norm in
every orthonormal basis. Any individual transition is dominated
by this norm without a dimension factor. -/

noncomputable section
open Matrix Finset MeasureTheory Filter Topology
open scoped ENNReal
variable {I : Type} [Fintype I] [DecidableEq I]

def fixedFrame (A : SA I) (M : Mat I) := (basis A).valᴴ * M * (basis A).val

theorem fixed_mul (A : SA I) (M N : Mat I) :
    fixedFrame A (M*N) = fixedFrame A M * fixedFrame A N := by
  have h : (basis A).val*(basis A).valᴴ=1 := (basis A).property.2
  unfold fixedFrame
  simp only [mul_assoc]
  rw [←mul_assoc (basis A).val (basis A).valᴴ,h,one_mul]

theorem fixed_line (A : SA I) (h : Function.Injective (E A)) (i : I) :
    fixedFrame A (line A (E A i)) = spot i := by
  have hu : (basis A).valᴴ*(basis A).val=1 := (basis A).property.1
  rw [line_eq _ h,fixedFrame,ray]
  simp only [mul_assoc,hu,mul_one]
  rw [←mul_assoc,hu,one_mul]

theorem fixed_value (A : SA I) : fixedFrame A A.val = diag (E A) := by
  have hu : (basis A).valᴴ*(basis A).val=1 := (basis A).property.1
  unfold fixedFrame
  rw [diagonalize A]
  simp only [mul_assoc,hu,mul_one]
  rw [←mul_assoc,hu,one_mul]

omit [DecidableEq I] in
theorem sum_entries (M : Mat I) : square (entries M) = ∑ i, ∑ j, ‖M i j‖^2 := by
  simp only [square,Coordinate,Fintype.sum_prod_type,Fintype.sum_bool,entries,
    if_true,Bool.false_eq_true,if_false,Complex.sq_norm,Complex.normSq_apply]
  simp only [pow_two]

theorem magnitude (M : Mat I) : square (entries M) = (M*Mᴴ).trace.re := by
  rw [sum_entries,Matrix.trace,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]

theorem magnitude_change (A : SA I) (M : Mat I) :
    square (entries (fixedFrame A M)) = square (entries M) := by
  have hu : (basis A).val*(basis A).valᴴ=1 := (basis A).property.2
  have hs : (fixedFrame A M)ᴴ = fixedFrame A Mᴴ := by
    simp only [fixedFrame,conjTranspose_mul,conjTranspose_conjTranspose,mul_assoc]
  rw [magnitude,hs,←fixed_mul,fixedFrame,trace_mul_cycle,hu,one_mul,magnitude]

theorem magnitude_line (A : SA I) (h : Function.Injective (E A)) (i : I) :
    square (entries (line A (E A i))) = 1 := by
  rw [←magnitude_change A,fixed_line A h,sum_entries]
  have row (j : I) : (∑ k, ‖spot i j k‖^2) = if j=i then (1:ℝ) else 0 := by
    rw [sum_eq_single j]
    · rw [spot,diagonal_apply_eq]
      split <;> simp
    · intro k _ hk
      rw [spot,diagonal_apply_ne _ (Ne.symm hk),norm_zero]
      norm_num
    exact fun h' => (h' (mem_univ _)).elim
  simp only [row,sum_ite_eq',mem_univ,if_true]

theorem entry_control (A : SA I) (M : Mat I) (i j : I) :
    ‖fixedFrame A M i j‖ ≤ Real.sqrt (square (entries M)) := by
  apply Real.le_sqrt_of_sq_le
  rw [←magnitude_change A M,sum_entries]
  exact (single_le_sum (fun k _ => sq_nonneg ‖fixedFrame A M i k‖) (mem_univ j)).trans
    (single_le_sum (fun l _ => sum_nonneg fun k _ => sq_nonneg ‖fixedFrame A M l k‖)
      (mem_univ i))
end

/-! ## Local information in the moving spectral resolution

Differentiate the eigenprojection equation in a fixed basis.
The diagonal gives the energy slope and each off-diagonal entry
is a transition divided by its own energy gap. -/

noncomputable section
open Matrix Finset MeasureTheory Filter Topology
open scoped ENNReal
variable {I : Type} [Fintype I] [DecidableEq I]
variable {H : ℝ → SA I} {a b : ℝ → ℝ} {t : ℝ}
variable {B : Mat I}

def speedMatrix (H : ℝ → SA I) (a : ℝ → ℝ) (t : ℝ) : Mat I :=
  Matrix.of fun i j => deriv (fun u => line (H u) (a u) i j) t

theorem Root.test_speed (ha : Root H a t) (hp : Pencil fun u => (H u).val)
    (S : Finset ℕ) : HasDerivAt (reading H a S) (test S (speedMatrix H a t)) t := by
  unfold reading test readSign
  apply HasDerivAt.fun_sum
  intro l _
  apply HasDerivAt.const_mul
  have hx := (ha.line_analytic hp l.1 l.2.1).differentiableAt.hasDerivAt
  by_cases hl : l.2.2 = true
  · simp only [entries,if_pos hl,speedMatrix,Matrix.of_apply]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hx
  simp only [entries,if_neg hl,speedMatrix,Matrix.of_apply]
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hx

private theorem derivative_mul (ha : Root H a t) (hp : Pencil fun u => (H u).val)
    (hd : ∀ i j, HasDerivAt (fun u => (H u).val i j) (B i j) t) :
    B*line (H t) (a t)+(H t).val*speedMatrix H a t =
      ((deriv a t:ℝ):ℂ) • line (H t) (a t) + (a t:ℂ) • speedMatrix H a t := by
  let P (u : ℝ) := line (H u) (a u)
  let X := speedMatrix H a t
  have hP (i j) : HasDerivAt (fun u => P u i j) (X i j) t :=
    (ha.line_analytic hp i j).differentiableAt.hasDerivAt
  have he (u : ℝ) : (H u).val * P u = (a u:ℂ) • P u := by
    obtain ⟨k,hk⟩ := ha.2.1 u
    unfold P
    rw [hk]
    exact eigenequation ..
  ext i j
  have hl : HasDerivAt (fun u => ((H u).val * P u) i j) ((B*P t+(H t).val*X) i j) t := by
    simp only [Matrix.add_apply,Matrix.mul_apply,←sum_add_distrib]
    exact HasDerivAt.fun_sum
      (A:=fun k u => (H u).val i k * P u k j)
      (A':=fun k => B i k * P t k j + (H t).val i k * X k j)
      (fun k _ => (hd i k).fun_mul (hP k j))
  simp only [he,Matrix.smul_apply,smul_eq_mul] at hl
  exact hl.unique (ha.1.differentiableAt.hasDerivAt.ofReal_comp.fun_mul (hP i j))

private theorem derivative_frame (ha : Root H a t) (hp : Pencil fun u => (H u).val)
    (hd : ∀ i j, HasDerivAt (fun u => (H u).val i j) (B i j) t)
    {i : I} (hi : a t = E (H t) i) (j : I) :
    fixedFrame (H t) B j i + (E (H t) j:ℂ) * fixedFrame (H t) (speedMatrix H a t) j i =
      ((deriv a t:ℝ):ℂ) * spot i j i +
        (E (H t) i:ℂ) * fixedFrame (H t) (speedMatrix H a t) j i := by
  have hadd (M N : Mat I) : fixedFrame (H t) (M+N) = fixedFrame (H t) M + fixedFrame (H t) N := by
    simp only [fixedFrame,mul_add,add_mul]
  have hc (c : ℂ) (M : Mat I) : fixedFrame (H t) (c • M) = c • fixedFrame (H t) M := by
    simp only [fixedFrame,Matrix.smul_mul,Matrix.mul_smul]
  have h := congrArg (fixedFrame (H t)) (derivative_mul ha hp hd)
  rw [hadd,hadd,hi,hc,hc,fixed_mul,fixed_mul,fixed_line _ ha.2.2,fixed_value] at h
  have hh := congrArg (fun M : Mat I => M j i) h
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,spot,diag,mul_diagonal,
    diagonal_mul,if_true,mul_one] at hh ⊢
  exact hh

theorem Root.diagonal (ha : Root H a t) (hp : Pencil fun u => (H u).val)
    (hd : ∀ i j, HasDerivAt (fun u => (H u).val i j) (B i j) t)
    {i : I} (hi : a t = E (H t) i) :
    fixedFrame (H t) B i i = ((deriv a t:ℝ):ℂ) := by
  have h := derivative_frame ha hp hd hi i
  rw [spot,diagonal_apply_eq,if_pos rfl,mul_one] at h
  exact add_right_cancel h

theorem Root.transition (ha : Root H a t) (hp : Pencil fun u => (H u).val)
    (hd : ∀ i j, HasDerivAt (fun u => (H u).val i j) (B i j) t)
    {i : I} (hi : a t = E (H t) i) {j : I} (hj : j ≠ i) :
    ‖fixedFrame (H t) B j i‖ ≤ |E (H t) i-E (H t) j| *
      Real.sqrt (square (entries (speedMatrix H a t))) := by
  have h := derivative_frame ha hp hd hi j
  rw [spot,diagonal_apply_ne _ hj,mul_zero,zero_add] at h
  rw [eq_sub_of_add_eq h,←sub_mul,←Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (entry_control ..) (abs_nonneg _)
end

#print axioms gap_integral
#print axioms probe_integral
#print axioms magnitude_line
#print axioms entry_control
#print axioms Root.diagonal
#print axioms Root.transition
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LevelCurves
