import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.LevelCurves.Plane
import Mathlib.Analysis.Matrix.Spectrum
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.LevelCurves.Band

/-! # Spectral lines by polynomial cofactors

At a simple root the adjugate is the rank-one projection
multiplied by the product of the gaps from that root. -/

namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LevelCurves
noncomputable section
open Matrix Finset MeasureTheory Filter Topology
open scoped ENNReal
variable {I : Type} [Fintype I] [DecidableEq I]
abbrev SA (I : Type) [Fintype I] [DecidableEq I] := selfAdjoint (Mat I)
def E (A : SA I) := A.2.isHermitian.eigenvalues
def basis (A : SA I) := A.2.isHermitian.eigenvectorUnitary
def diag (v : I → ℝ) := Matrix.diagonal fun i => (v i:ℂ)
def spot (i : I) : Mat I := Matrix.diagonal fun j => if j=i then 1 else 0

def ray (A : SA I) (i : I) :=
  (basis A).val * spot i * (basis A).valᴴ

def mark (A : SA I) (i : I) :=
  ∏ j ∈ univ.erase i, ((E A i:ℂ)-E A j)

def line (A : SA I) (e : ℝ) : Mat I :=
  ((shift A.val e).adjugate.trace)⁻¹ • (shift A.val e).adjugate

theorem diagonalize (A : SA I) :
    A.val = (basis A).val * diag (E A) * (basis A).valᴴ :=
  A.2.isHermitian.spectral_theorem

theorem rotate_shift (A : SA I) (e : ℝ) :
    shift A.val e = (basis A).val *
      (diagonal fun i => ((e:ℂ)-E A i)) * (basis A).valᴴ := by
  have hu : (basis A).val*(basis A).valᴴ = 1 := (basis A).property.2
  rw [←Matrix.diagonal_sub (fun _ : I => (e:ℂ)) (fun i => (E A i:ℂ)),mul_sub,sub_mul]
  have he : diagonal (fun _ : I => (e:ℂ)) = (e:ℂ) • (1 : Mat I) := by
    ext i j
    by_cases h : i=j <;> simp [h]
  dsimp only [shift]
  rw [he,Matrix.mul_smul,Matrix.smul_mul,mul_one,hu]
  exact congrArg (fun B => (e:ℂ) • (1 : Mat I) - B) (diagonalize A)

private theorem cancel_det (U V : Mat I) (h : V*U=1) : V.det*U.det=1 := by
  rw [←det_mul,h,det_one]

private theorem flip (U V : Mat I) (h : U*V=1) : V.adjugate = V.det • U := by
  calc
    _ = U * (V * V.adjugate) := by rw [←mul_assoc,h,one_mul]
    _ = _ := by rw [mul_adjugate,Matrix.mul_smul,mul_one]

private theorem conjugate_adj (U : unitaryGroup I ℂ) (A : Mat I) :
    (U.val*A*U.valᴴ).adjugate = U.val*A.adjugate*U.valᴴ := by
  rw [adjugate_mul_distrib,adjugate_mul_distrib,
    flip U.val U.valᴴ U.property.2,flip U.valᴴ U.val U.property.1,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    cancel_det U.val U.valᴴ U.property.1,one_smul,mul_assoc]

theorem shift_det (A : SA I) (e : ℝ) :
    (shift A.val e).det = ∏ i, ((e:ℂ)-E A i) := by
  let U := basis A
  rw [rotate_shift,det_mul,det_mul,det_diagonal,mul_assoc,mul_left_comm,
    cancel_det U.valᴴ U.val U.property.2,mul_one]

theorem mark_ne (A : SA I) (h : Function.Injective (E A)) (i : I) : mark A i ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hj =>
    sub_ne_zero.mpr (Complex.ofReal_injective.ne (h.ne (mem_erase.mp hj).1.symm))

theorem cofactor_at (A : SA I) (i : I) :
    (shift A.val (E A i)).adjugate = mark A i • ray A i := by
  rw [rotate_shift,conjugate_adj,adjugate_diagonal]
  have he : (fun j => ∏ k ∈ univ.erase j, ((E A i:ℂ)-E A k)) =
      mark A i • (fun j => if j=i then (1:ℂ) else 0) := by
    funext j
    rw [Pi.smul_apply,smul_eq_mul]
    by_cases hj : j=i
    · rw [if_pos hj,mul_one,hj]
      rfl
    rw [if_neg hj,mul_zero]
    exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj,mem_univ i⟩) (sub_self _)
  rw [he,diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]
  rfl

theorem ray_trace (A : SA I) (i : I) : (ray A i).trace = 1 := by
  rw [ray,trace_mul_cycle,show (basis A).valᴴ*(basis A).val=1 from (basis A).property.1,
    one_mul,spot,trace_diagonal]
  simp

theorem ray_hermitian (A : SA I) (i : I) : (ray A i).IsHermitian := by
  have hs : (spot i)ᴴ = spot i := by
    ext j k
    by_cases h : j=k <;> simp [spot,h,Ne.symm]
  rw [IsHermitian,ray,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,hs,
    mul_assoc]

theorem trace_minor (A : SA I) (i : I) :
    (shift A.val (E A i)).adjugate.trace = mark A i := by
  rw [cofactor_at,trace_smul,ray_trace,smul_eq_mul,mul_one]

theorem line_eq (A : SA I) (h : Function.Injective (E A)) (i : I) :
    line A (E A i) = ray A i := by
  rw [line,trace_minor,cofactor_at,inv_smul_smul₀ (mark_ne A h i)]

theorem shift_root (A : SA I) (i : I) : (shift A.val (E A i)).det=0 := by
  rw [shift_det]
  exact prod_eq_zero (mem_univ i) (sub_self _)

theorem eigenequation (A : SA I) (i : I) :
    A.val * line A (E A i) = (E A i:ℂ) • line A (E A i) := by
  have h : shift A.val (E A i) * line A (E A i) = 0 := by
    rw [line,Matrix.mul_smul,mul_adjugate,shift_root,zero_smul,smul_zero]
  rw [shift,sub_mul,sub_eq_zero] at h
  rw [←h]
  ext j k
  rw [diagonal_mul,Matrix.smul_apply,smul_eq_mul]
end

/-! ## Regular roots of the secular polynomial

The vertical slope is the product of the gaps. A spectral gap
passes through a fixed height transversally precisely when the
second translated curve has nonzero slope along the first. -/

noncomputable section
open Matrix Finset MeasureTheory Filter Topology
open scoped ENNReal
variable {I : Type} [Fintype I] [DecidableEq I]
variable {H : ℝ → SA I} {a b : ℝ → ℝ} {t : ℝ}

theorem vertical (A : SA I) (i : I) :
    HasDerivAt (fun e => (shift A.val e).det) (mark A i) (E A i) := by
  let r (j : I) (e : ℝ) := (e:ℂ)-E A j
  let F (e : ℝ) := ∏ j ∈ univ.erase i, r j e
  have hd (S : Finset I) : DifferentiableAt ℝ (fun e => ∏ j ∈ S, r j e) (E A i) := by
    induction S using Finset.induction_on with
    | empty => simp only [prod_empty]; exact differentiableAt_const _
    | insert j S hj ih =>
      simp only [prod_insert hj]
      exact (HasDerivAt.sub_const (E A j:ℂ) (hasDerivAt_id' (E A i)).ofReal_comp).differentiableAt.fun_mul ih
  have hf : DifferentiableAt ℝ F (E A i) := hd _
  have hv : HasDerivAt (r i) 1 (E A i) := by
    simpa only [Complex.ofReal_one] using
      (HasDerivAt.sub_const (E A i:ℂ) (hasDerivAt_id' (E A i)).ofReal_comp)
  have he : (fun e => (shift A.val e).det) = fun e => r i e * F e := by
    funext e
    rw [shift_det]
    exact (mul_prod_erase univ (fun j => r j e) (mem_univ i)).symm
  rw [he]
  simpa only [one_mul,show r i (E A i)=0 from sub_self _,zero_mul,add_zero,
    show F (E A i)=mark A i from rfl] using hv.fun_mul hf.hasDerivAt

def Root (H : ℝ → SA I) (a : ℝ → ℝ) (t : ℝ) : Prop :=
  AnalyticAt ℝ a t ∧ (∀ u, ∃ i, a u = E (H u) i) ∧ Function.Injective (E (H t))

abbrev curve (H : ℝ → SA I) := secular (fun t => (H t).val)

theorem Root.zero (ha : Root H a t) (u : ℝ) : curve H u (a u)=0 := by
  obtain ⟨i,hi⟩ := ha.2.1 u
  rw [hi]
  exact shift_root (H u) i

theorem Root.flat (ha : Root H a t) :
    HasDerivAt (fun u => curve H u (a u)) 0 t := by
  simp only [ha.zero]
  exact hasDerivAt_const _ _

theorem Root.normal (ha : Root H a t) :
    ∃ d : ℂ, HasDerivAt (curve H t) d (a t) ∧ d ≠ 0 := by
  obtain ⟨i,hi⟩ := ha.2.1 t
  rw [hi]
  exact ⟨_,vertical (H t) i,mark_ne _ ha.2.2 i⟩

theorem Root.cross {g : ℝ → ℝ → ℂ} {w : ℂ} (ha : Root H a t)
    (hz : g t (a t)=0) (hd : HasDerivAt (fun u => g u (a u)) w t) (hn : w ≠ 0) :
    Transverse (curve H) g t (a t) := by
  obtain ⟨d,hd',hn'⟩ := ha.normal
  exact ⟨ha.zero t,hz,a,_,d,w,rfl,ha.1.differentiableAt.hasDerivAt,
    hd',hn',ha.flat,hd,hn⟩

theorem gap_cross (hp : Pencil fun u => (H u).val)
    (ha : Root H a t) (hb : Root H b t) {c : ℝ} (he : b t-a t=c)
    (hn : deriv b t - deriv a t ≠ 0) :
    Transverse (curve H) (fun u e => curve H u (e+c)) t (a t) := by
  obtain ⟨A,B,_,_,h⟩ := hp.secular.2 t (b t)
  have hk : a t+c=b t := by linarith only [he]
  have hs := slopes h (hasDerivAt_id' t) (HasDerivAt.add_const c ha.1.differentiableAt.hasDerivAt) rfl hk
  apply ha.cross (by rw [hk,hb.zero]) hs
  obtain ⟨d,hd,hnd⟩ := hb.normal
  have h₁ := hd.unique (slopes h (hasDerivAt_const (b t) t) (hasDerivAt_id' _) rfl rfl)
  have h₂ := hb.flat.unique (slopes h (hasDerivAt_id' t) hb.1.differentiableAt.hasDerivAt rfl rfl)
  simp only [Complex.ofReal_zero,Complex.ofReal_one,one_mul,zero_mul,zero_add] at h₁ h₂ ⊢
  intro he'
  have hh := mul_ne_zero (Complex.ofReal_ne_zero.mpr hn) hnd
  apply hh
  rw [h₁,Complex.ofReal_sub]
  linear_combination -h₂ - he'
end

/-! ## Signed projections of moving eigenlines

A real linear test of a Hermitian matrix has a complex linear
extension. Apply the extension to the adjugate to price a regular
crossing without clearing the other eigenvalues separately. -/

noncomputable section
open Matrix Finset MeasureTheory Filter Topology
open scoped ENNReal
variable {I : Type} [Fintype I] [DecidableEq I]
variable {H : ℝ → SA I} {a b : ℝ → ℝ} {t : ℝ}
open GaloisForLFunctions.PrimeTorusTheory
open scoped ComplexConjugate

abbrev Coordinate (I : Type) := I × I × Bool

def entries (A : Mat I) (l : Coordinate I) : ℝ :=
  if l.2.2 then (A l.1 l.2.1).re else (A l.1 l.2.1).im

def test (S : Finset ℕ) (A : Mat I) := readSign S (entries A)

private def extend (A : Mat I) (l : Coordinate I) : ℂ :=
  let x := A l.1 l.2.1
  let y := A l.2.1 l.1
  if l.2.2 then (1/2:ℂ)*(x+y) else (-Complex.I/2)*(x-y)

private def probe (S : Finset ℕ) (A : Mat I) :=
  ∑ l : Coordinate I, (sgn S ((Fintype.equivFin (Coordinate I)) l).val : ℂ) * extend A l

omit [DecidableEq I] in
private theorem probe_smul (S : Finset ℕ) (A : Mat I) (c : ℂ) :
    probe S (c • A) = c*probe S A := by
  rw [probe,probe,Finset.mul_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [extend,Matrix.smul_apply,smul_eq_mul]
  split <;> ring

omit [DecidableEq I] in
private theorem probe_test (S : Finset ℕ) (A : Mat I) (h : A.IsHermitian) :
    probe S A = (test S A:ℂ) := by
  rw [probe,test,readSign,Complex.ofReal_sum]
  refine sum_congr rfl fun l _ => ?_
  have he : A l.2.1 l.1 = conj (A l.1 l.2.1) := (h.apply _ _).symm
  rw [Complex.ofReal_mul]
  congr 1
  simp only [extend,entries,he]
  split
  · rw [Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  rw [Complex.sub_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
  linear_combination -(↑(A l.1 l.2.1).im : ℂ) * Complex.I_sq

private theorem plane_probe (hp : Pencil fun u => (H u).val) (S : Finset ℕ) :
    Plane (Fintype.card I) (fun u e => probe S (minor (fun t => (H t).val) u e)) := by
  unfold probe
  apply Plane.sum _ (fun l u e =>
    (sgn S ((Fintype.equivFin (Coordinate I)) l).val : ℂ)*extend (minor (fun t => (H t).val) u e) l)
  intro l _
  apply Plane.scale
  dsimp only [extend]
  by_cases hl : l.2.2 = true
  · simp only [if_pos hl]
    exact ((hp.minor_plane _ _).add (hp.minor_plane _ _)).scale _
  simp only [if_neg hl]
  exact ((hp.minor_plane _ _).sub (hp.minor_plane _ _)).scale _

def reading (H : ℝ → SA I) (a : ℝ → ℝ) (S : Finset ℕ) (t : ℝ) :=
  test S (line (H t) (a t))

theorem Root.line_analytic (ha : Root H a t) (hp : Pencil fun u => (H u).val) (i j : I) :
    AnalyticAt ℝ (fun u => line (H u) (a u) i j) t := by
  obtain ⟨k,hk⟩ := ha.2.1 t
  have hn : (minor (fun u => (H u).val) t (a t)).trace ≠ 0 := by
    rw [hk,minor,trace_minor]
    exact mark_ne _ ha.2.2 _
  have hx := analytic_plane (hp.minor_plane i j) (analyticAt_id : AnalyticAt ℝ id t) ha.1
  have hy := analytic_plane hp.trace (analyticAt_id : AnalyticAt ℝ id t) ha.1
  simp only [line,Matrix.smul_apply,smul_eq_mul,←div_eq_inv_mul]
  exact hx.div hy hn

theorem Root.reading_analytic (ha : Root H a t) (hp : Pencil fun u => (H u).val)
    (S : Finset ℕ) : AnalyticAt ℝ (reading H a S) t := by
  unfold reading test readSign
  apply Finset.analyticAt_fun_sum
  intro l _
  apply AnalyticAt.fun_mul analyticAt_const
  have hx := ha.line_analytic hp l.1 l.2.1
  by_cases hl : l.2.2 = true
  · simp only [entries,if_pos hl]
    exact (Complex.reCLM.analyticAt _).comp hx
  simp only [entries,if_neg hl]
  exact (Complex.imCLM.analyticAt _).comp hx

def levelTest (S : Finset ℕ) (u : ℝ) (A : Mat I) := probe S A - (u:ℂ)*A.trace

private theorem at_root (A : SA I) (i : I) (S : Finset ℕ) (u : ℝ) :
    levelTest S u (shift A.val (E A i)).adjugate =
      ((test S (line A (E A i)):ℂ)-u)*(shift A.val (E A i)).adjugate.trace := by
  rw [levelTest,trace_minor,cofactor_at,probe_smul,probe_test _ _ (ray_hermitian ..)]
  by_cases h : mark A i=0
  · rw [h,zero_mul,mul_zero,mul_zero,sub_zero]
  rw [line,trace_minor,cofactor_at,inv_smul_smul₀ h]
  ring

def testCurve (H : ℝ → SA I) (S : Finset ℕ) (u r e : ℝ) :=
  levelTest S u (shift (H r).val e).adjugate

theorem test_plane (hp : Pencil fun u => (H u).val) (S : Finset ℕ) (u : ℝ) :
    Plane (Fintype.card I) (testCurve H S u) :=
  (plane_probe hp S).sub (hp.trace.scale (u:ℂ))

theorem test_cross (hp : Pencil fun u => (H u).val) (ha : Root H a t)
    (S : Finset ℕ) (u : ℝ) (he : reading H a S t=u) (hn : deriv (reading H a S) t ≠ 0) :
    Transverse (curve H) (testCurve H S u) t (a t) := by
  let w (r : ℝ) := (shift (H r).val (a r)).adjugate.trace
  have hw : DifferentiableAt ℝ w t :=
    hp.trace.along (a:=id) differentiableAt_id ha.1.differentiableAt
  have hz : w t ≠ 0 := by
    obtain ⟨i,hi⟩ := ha.2.1 t
    unfold w
    rw [hi,trace_minor]
    exact mark_ne _ ha.2.2 _
  have hv (r : ℝ) : testCurve H S u r (a r) = ((reading H a S r : ℂ)-u)*w r := by
    obtain ⟨i,hi⟩ := ha.2.1 r
    unfold testCurve reading w
    rw [hi]
    exact at_root ..
  have hd := (HasDerivAt.sub_const (u:ℂ)
    (ha.reading_analytic hp S).differentiableAt.hasDerivAt.ofReal_comp).fun_mul hw.hasDerivAt
  simp only [he,sub_self,zero_mul,add_zero] at hd
  refine ha.cross (by rw [hv,he,sub_self,zero_mul]) ?_ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hn) hz)
  simp only [hv]
  exact hd
end

#print axioms line_eq
#print axioms eigenequation
#print axioms gap_cross
#print axioms test_cross
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LevelCurves
