import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.MomentVolume.Grid
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions

/-! # Plane polynomials with controlled divided differences

Keep both coordinates in the same polynomial ring. The degree is
charged at multiplication and stays unchanged at addition. -/

namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LevelCurves
noncomputable section
open Finset MvPolynomial
open SpectralJets.MomentResponse.LinearSections.MomentVolume
variable {r s : ℕ} {f g : ℝ → ℝ → ℂ}

abbrev Bivar := Poly 2
def point (t e : ℝ) : Fin 2 → ℂ := fun i => if i=0 then t else e
def valAt (P : Bivar) (t e : ℝ) := eval (point t e) P

def Plane (r : ℕ) (f : ℝ → ℝ → ℂ) : Prop :=
  (∃ P : Bivar, P.totalDegree ≤ r ∧ ∀ t e, f t e = valAt P t e) ∧
  ∀ t e, ∃ A B : Bivar, A.totalDegree ≤ r ∧ B.totalDegree ≤ r ∧
    ∀ u v, f u v - f t e =
      ((u:ℂ)-t)*valAt A u v + ((v:ℂ)-e)*valAt B u v

theorem Plane.mono (hf : Plane r f) (h : r ≤ s) : Plane s f := by
  obtain ⟨⟨P,hp,he⟩,hd⟩ := hf
  refine ⟨⟨P,hp.trans h,he⟩,fun t e => ?_⟩
  obtain ⟨A,B,ha,hb,he'⟩ := hd t e
  exact ⟨A,B,ha.trans h,hb.trans h,he'⟩

theorem Plane.const (c : ℂ) : Plane r (fun _ _ => c) := by
  refine ⟨⟨C c,by simp,by simp [valAt]⟩,fun _ _ => ⟨0,0,by simp,by simp,?_⟩⟩
  simp [valAt]

theorem Plane.time : Plane 1 (fun t _ => (t:ℂ)) := by
  refine ⟨⟨X 0,by simp,by simp [valAt,point]⟩,fun _ _ => ⟨1,0,by simp,by simp,?_⟩⟩
  simp [valAt]

theorem Plane.energy : Plane 1 (fun _ e => (e:ℂ)) := by
  refine ⟨⟨X 1,by simp,by simp [valAt,point]⟩,fun _ _ => ⟨0,1,by simp,by simp,?_⟩⟩
  simp [valAt]

theorem Plane.add (hf : Plane r f) (hg : Plane r g) :
    Plane r (fun t e => f t e + g t e) := by
  obtain ⟨⟨P,hp,hf⟩,df⟩ := hf
  obtain ⟨⟨Q,hq,hg⟩,dg⟩ := hg
  refine ⟨⟨P+Q,(totalDegree_add ..).trans (max_le hp hq),?_⟩,fun t e => ?_⟩
  · simp [hf,hg,valAt]
  obtain ⟨A,B,ha,hb,h⟩ := df t e
  obtain ⟨U,V,hu,hv,k⟩ := dg t e
  refine ⟨A+U,B+V,(totalDegree_add ..).trans (max_le ha hu),
    (totalDegree_add ..).trans (max_le hb hv),fun u v => ?_⟩
  rw [add_sub_add_comm,h,k]
  simp only [valAt,map_add]
  ring

theorem Plane.mul (hf : Plane r f) (hg : Plane s g) :
    Plane (r+s) (fun t e => f t e * g t e) := by
  obtain ⟨⟨P,hp,hf⟩,df⟩ := hf
  obtain ⟨⟨Q,hq,hg⟩,dg⟩ := hg
  refine ⟨⟨P*Q,(totalDegree_mul ..).trans (Nat.add_le_add hp hq),?_⟩,fun t e => ?_⟩
  · simp [hf,hg,valAt]
  obtain ⟨A,B,ha,hb,h⟩ := df t e
  obtain ⟨U,V,hu,hv,k⟩ := dg t e
  have hd (a b : Bivar) (h₁ : a.totalDegree ≤ r) (h₂ : b.totalDegree ≤ s) :
      (a*Q+C (f t e)*b).totalDegree ≤ r+s := by
    refine (totalDegree_add ..).trans (max_le
      ((totalDegree_mul ..).trans (Nat.add_le_add h₁ hq)) ?_)
    apply (totalDegree_mul ..).trans
    rw [totalDegree_C,zero_add]
    omega
  refine ⟨_,_,hd A U ha hu,hd B V hb hv,fun u v => ?_⟩
  rw [show f u v*g u v - f t e*g t e =
    (f u v-f t e)*g u v + f t e*(g u v-g t e) by ring,h,k,hg u v]
  simp only [valAt,map_mul,map_add,eval_C]
  ring

theorem Plane.scale (c : ℂ) (hf : Plane r f) : Plane r (fun t e => c*f t e) :=
  ((Plane.const (r:=0) c).mul hf).mono (Nat.zero_add r).le

theorem Plane.sub (hf : Plane r f) (hg : Plane r g) :
    Plane r (fun t e => f t e - g t e) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem Plane.sum {I : Type*} (S : Finset I) (a : I → ℝ → ℝ → ℂ)
    (h : ∀ i ∈ S, Plane r (a i)) : Plane r (fun t e => ∑ i ∈ S, a i t e) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Plane.const (r:=r) 0)
  | insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Plane.prod {I : Type*} (S : Finset I) (a : I → ℝ → ℝ → ℂ)
    (h : ∀ i ∈ S, Plane 1 (a i)) : Plane S.card (fun t e => ∏ i ∈ S, a i t e) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [prod_empty,card_empty] using (Plane.const (r:=0) 1)
  | insert i S hi ih =>
    simp only [prod_insert hi,card_insert_of_notMem hi]
    rw [Nat.add_comm]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))
end

/-! ## Counting transversal crossings on all spectral sheets at once

The first curve has a nonzero vertical derivative. The derivative
of the second along its graph is nonzero at a transversal crossing.
The determinant of the divided differences separates that crossing
from every other common zero, including singular zeros. -/

noncomputable section
open Finset MvPolynomial
open SpectralJets.MomentResponse.LinearSections.MomentVolume
variable {r s : ℕ} {f g : ℝ → ℝ → ℂ}

theorem polynomial_along (P : Bivar) {a b : ℝ → ℝ} {x : ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    DifferentiableAt ℝ (fun y => valAt P (a y) (b y)) x := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [valAt,eval_C]; exact differentiableAt_const _
  | add p q hp hq =>
    simp only [valAt,map_add]
    exact hp.fun_add hq
  | mul_X p i hp =>
    simp only [valAt,map_mul,eval_X]
    apply DifferentiableAt.fun_mul hp
    by_cases h : i=0
    · simpa only [point,if_pos h] using ha.hasDerivAt.ofReal_comp.differentiableAt
    simpa only [point,if_neg h] using hb.hasDerivAt.ofReal_comp.differentiableAt

theorem Plane.along (hf : Plane r f) {a b : ℝ → ℝ} {x : ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    DifferentiableAt ℝ (fun y => f (a y) (b y)) x := by
  obtain ⟨P,_,h⟩ := hf.1
  simp only [h]
  exact polynomial_along P ha hb

theorem slopes {A B : Bivar} {t e : ℝ}
    (h : ∀ u v, f u v - f t e =
      ((u:ℂ)-t)*valAt A u v + ((v:ℂ)-e)*valAt B u v)
    {a b : ℝ → ℝ} {x da db : ℝ}
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x)
    (hat : a x = t) (hbe : b x = e) :
    HasDerivAt (fun y => f (a y) (b y)) ((da:ℂ)*valAt A t e + (db:ℂ)*valAt B t e) x := by
  have hA := (polynomial_along A ha.differentiableAt hb.differentiableAt).hasDerivAt
  have hB := (polynomial_along B ha.differentiableAt hb.differentiableAt).hasDerivAt
  have hd := HasDerivAt.add_const (f t e)
    (((HasDerivAt.sub_const (t:ℂ) ha.ofReal_comp).fun_mul hA).fun_add
      ((HasDerivAt.sub_const (e:ℂ) hb.ofReal_comp).fun_mul hB))
  simp only [hat,hbe,sub_self,zero_mul,add_zero] at hd
  simpa only [←h,sub_add_cancel] using hd

def Transverse (f g : ℝ → ℝ → ℂ) (t e : ℝ) : Prop :=
  f t e=0 ∧ g t e=0 ∧ ∃ (a : ℝ → ℝ) (v : ℝ) (d b : ℂ), a t=e ∧ HasDerivAt a v t ∧
    HasDerivAt (f t) d e ∧ d ≠ 0 ∧ HasDerivAt (fun u => f u (a u)) 0 t ∧
    HasDerivAt (fun u => g u (a u)) b t ∧ b ≠ 0

private theorem separate (hf : Plane r f) (hg : Plane s g) {t e : ℝ}
    (h : Transverse f g t e) :
    ∃ P : Bivar, P.totalDegree ≤ r+s ∧ valAt P t e ≠ 0 ∧
      ∀ u v, f u v=0 → g u v=0 → (t,e) ≠ (u,v) → valAt P u v = 0 := by
  obtain ⟨A,B,hA,hB,k⟩ := hf.2 t e
  obtain ⟨C,D,hC,hD,l⟩ := hg.2 t e
  obtain ⟨hf0,hg0,a,v,d,b,he,ha,hd,hnd,hz,hb,hnb⟩ := h
  refine ⟨B*C-A*D,(totalDegree_sub ..).trans (max_le
    ((totalDegree_mul ..).trans (Nat.add_le_add hB hC))
    ((totalDegree_mul ..).trans (Nat.add_le_add hA hD))),?_,?_⟩
  · have h₁ := hd.unique (slopes k (hasDerivAt_const e t) (hasDerivAt_id' e) rfl rfl)
    have h₂ := hz.unique (slopes k (hasDerivAt_id' t) ha rfl he)
    have h₃ := hb.unique (slopes l (hasDerivAt_id' t) ha rfl he)
    simp only [Complex.ofReal_zero,Complex.ofReal_one,one_mul,zero_mul,zero_add] at h₁ h₂ h₃
    have hh : valAt (B*C-A*D) t e = d*b := by
      have h₄ : valAt A t e = -(v:ℂ)*valAt B t e := by
        rw [neg_mul,eq_neg_iff_add_eq_zero]; exact h₂.symm
      rw [h₁,h₃]
      simp only [valAt,map_sub,map_mul] at h₄ ⊢
      rw [h₄]
      ring
    rw [hh]
    exact mul_ne_zero hnd hnb
  intro u w hu hw hne
  have h₁ := k u w
  have h₂ := l u w
  rw [hu,hf0,sub_zero] at h₁
  rw [hw,hg0,sub_zero] at h₂
  simp only [valAt,map_sub,map_mul] at h₁ h₂ ⊢
  by_cases htv : u=t
  · have hn : (w:ℂ)-e ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne
      (fun h => hne (Prod.ext htv.symm h.symm)))
    apply (mul_eq_zero.mp (show ((w:ℂ)-e)*_ = 0 from ?_)).resolve_left hn
    linear_combination -(eval (point u w) C)*h₁ + (eval (point u w) A)*h₂
  have hn := sub_ne_zero.mpr (Complex.ofReal_injective.ne htv)
  apply (mul_eq_zero.mp (show ((u:ℂ)-t)*_ = 0 from ?_)).resolve_left hn
  linear_combination (eval (point u w) D)*h₁ - (eval (point u w) B)*h₂

theorem intersections {I : Type} [Fintype I] (hf : Plane r f) (hg : Plane s g)
    (t e : I → ℝ) (hin : Function.Injective (fun i => (t i,e i)))
    (h : ∀ i, Transverse f g (t i) (e i)) :
    Fintype.card I ≤ (r+s+1)^2 := by
  choose p hp hn hz using fun i => separate hf hg (h i)
  exact fiber_card (fun i => point (t i) (e i)) p hp hn fun i j hij =>
    hz i _ _ (h j).1 (h j).2.1 (hin.ne hij)
end

/-! ## Polynomial curves for gaps and projectors

Translating the energy does not increase the degree. A matrix
entry of the adjugate is another determinant of the same size
with one row replaced by constants. -/

noncomputable section
open Matrix Finset Filter Topology
variable {I : Type} [Fintype I] [DecidableEq I]
open MvPolynomial

abbrev Mat (I : Type) := Matrix I I ℂ
def shift (A : Mat I) (e : ℝ) := diagonal (fun _ => (e:ℂ)) - A

theorem analytic_plane {r : ℕ} {f : ℝ → ℝ → ℂ} (hp : Plane r f)
    {a b : ℝ → ℝ} {t : ℝ} (ha : AnalyticAt ℝ a t) (hb : AnalyticAt ℝ b t) :
    AnalyticAt ℝ (fun s => f (a s) (b s)) t := by
  obtain ⟨P,hd,he⟩ := hp.1
  simp only [he,valAt]
  clear hd he
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    apply hp.fun_mul
    by_cases hi : i=0
    · simp only [point,if_pos hi]
      exact (Complex.ofRealCLM.analyticAt _).comp ha
    simp only [point,if_neg hi]
    exact (Complex.ofRealCLM.analyticAt _).comp hb

theorem Plane.det {A : ℝ → ℝ → Mat I} (h : ∀ i j, Plane 1 (fun t e => A t e i j)) :
    Plane (Fintype.card I) (fun t e => (A t e).det) := by
  simp only [Matrix.det_apply']
  apply Plane.sum _ (fun σ t e => ((Equiv.Perm.sign σ : ℤ):ℂ)*∏ i, A t e (σ i) i)
  intro σ _
  apply Plane.scale
  simpa only [Finset.card_univ] using
    Plane.prod univ (fun i t e => A t e (σ i) i) (fun i _ => h _ _)

theorem Plane.cofactor {A : ℝ → ℝ → Mat I} (h : ∀ i j, Plane 1 (fun t e => A t e i j))
    (i j : I) : Plane (Fintype.card I) (fun t e => (A t e).adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  apply Plane.det
  intro k l
  by_cases hk : k = j
  · simp only [Matrix.updateRow_apply,if_pos hk]
    exact Plane.const _
  simp only [Matrix.updateRow_apply,if_neg hk]
  exact h _ _

/-- A linear Hermitian pencil may have permanent degeneracies.
Only the simple parameters will contribute to the bounds. -/
def Pencil (H : ℝ → Mat I) : Prop :=
  ∃ A B : Mat I, ∀ t, H t = A + (t:ℂ) • B

omit [Fintype I] in
theorem Pencil.linear {H : ℝ → Mat I} (h : Pencil H) (c : ℝ) (i j : I) :
    Plane 1 (fun t e => shift (H t) (e+c) i j) := by
  obtain ⟨A,B,h⟩ := h
  have hl : Plane 1 (fun t _ => H t i j) := by
    simp only [h,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    simpa only [mul_comm (B i j)] using
      (Plane.const (A i j)).add (Plane.time.scale (B i j))
  simp only [shift,Matrix.sub_apply,diagonal_apply]
  apply Plane.sub _ hl
  by_cases hij : i=j
  · simp only [if_pos hij,Complex.ofReal_add]
    exact Plane.energy.add (Plane.const _)
  simp only [if_neg hij]
  exact Plane.const _

def secular (H : ℝ → Mat I) (t e : ℝ) := (shift (H t) e).det
def minor (H : ℝ → Mat I) (t e : ℝ) := (shift (H t) e).adjugate

theorem Pencil.graph {H : ℝ → Mat I} (h : Pencil H) (c : ℝ) :
    Plane (Fintype.card I) (fun t e => secular H t (e+c)) :=
  Plane.det (A:=fun t e => shift (H t) (e+c)) (h.linear c)

theorem Pencil.secular {H : ℝ → Mat I} (h : Pencil H) :
    Plane (Fintype.card I) (secular H) := by
  simpa only [add_zero] using h.graph 0

theorem Pencil.minor_plane {H : ℝ → Mat I} (h : Pencil H) (i j : I) :
    Plane (Fintype.card I) (fun t e => minor H t e i j) := by
  simpa only [minor,add_zero] using Plane.cofactor
    (A:=fun t e => shift (H t) (e+0)) (h.linear 0) i j

theorem Pencil.trace {H : ℝ → Mat I} (h : Pencil H) :
    Plane (Fintype.card I) (fun t e => (minor H t e).trace) :=
  Plane.sum univ (fun i t e => minor H t e i i) (fun i _ => h.minor_plane i i)
end

#print axioms Plane.prod
#print axioms intersections
#print axioms Pencil.graph
#print axioms Pencil.trace
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LevelCurves
