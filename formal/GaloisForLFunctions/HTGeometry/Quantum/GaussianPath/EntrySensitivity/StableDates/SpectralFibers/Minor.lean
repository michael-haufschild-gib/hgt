import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.SpectralFibers.Curves
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Law.Submersion
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # A date replacing one local coordinate

A null test on a differentiable record forces a Jacobian minor to
vanish. At analytic points the minor must then vanish locally, up
to a null exceptional set. -/

namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers
noncomputable section
open Set MeasureTheory Filter Topology
open SpectralJets.SelectedDates SpectralJets.SelectedDates.AlgebraicCurves
open SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
variable {n r : ℕ}
variable (B : Fields r →L[ℝ] Fields n) (Y : Fields n → Fields r)

/-- Rank on a fixed plane of couplings. -/
def Regular (x : Fields n) := Function.Injective ((fderiv ℝ Y x).comp B)

private def minor (x : Fields n) :=
  (LinearMap.toMatrix' ((fderiv ℝ Y x).comp B).toLinearMap).det

theorem regular_iff (x : Fields n) : Regular B Y x ↔ minor B Y x ≠ 0 := by
  let A := ((fderiv ℝ Y x).comp B).toLinearMap
  have he : (LinearMap.toMatrix' A).mulVec = A := by
    funext y
    rw [←Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  rw [minor,←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det,
    ←Matrix.mulVec_injective_iff_isUnit,he]
  rfl

private theorem analytic_minor {x : Fields n} (hy : AnalyticAt ℝ Y x) :
    AnalyticAt ℝ (minor B Y) x := by
  let M (u : Fields n) := LinearMap.toMatrix' ((fderiv ℝ Y u).comp B).toLinearMap
  have ha (i j) : AnalyticAt ℝ (fun u => M u i j) x := by
    simp only [M,LinearMap.toMatrix'_apply]
    have h := ((ContinuousLinearMap.apply ℝ (Fields r) (B (Pi.single j 1))).analyticAt _).comp
      hy.fderiv
    exact ((ContinuousLinearMap.proj (R:=ℝ) i).analyticAt _).comp h
  have hp (σ : Equiv.Perm (Fin r)) (s : Finset (Fin r)) :
      AnalyticAt ℝ (fun u => ∏ i ∈ s, M u (σ i) i) x := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact analyticAt_const
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (ha (σ i) i).mul ih
  change AnalyticAt ℝ (fun u => (M u).det) x
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (hp σ _)

theorem regular_near {x : Fields n} (hy : AnalyticAt ℝ Y x) (hr : Regular B Y x) :
    ∀ᶠ u in 𝓝 x, Regular B Y u := by
  have h := (analytic_minor B Y hy).continuousAt.eventually_ne ((regular_iff B Y x).mp hr)
  exact h.mono fun u hu => (regular_iff B Y u).mpr hu

theorem ae_regular_or_absent :
    ∀ᵐ x ∂volume, AnalyticAt ℝ Y x → ¬Regular B Y x → ∀ᶠ u in 𝓝 x, ¬Regular B Y u := by
  filter_upwards [ae_germ (minor B Y)] with x hh ha hv
  have hz : minor B Y x=0 := not_ne_iff.mp (mt (regular_iff B Y x).mpr hv)
  exact (hh (analytic_minor B Y ha) hz).mono fun u hu hr => (regular_iff B Y u).mp hr hu

/- A null test may depend on an independent translation in the
measured plane, in particular on all couplings outside that plane. -/
open private extend_strict from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Law.Submersion

theorem ae_regular_test {N : Set (Fields n × Fields r)} (hN : volume N=0) :
    ∀ᵐ x ∂volume, AnalyticAt ℝ Y x → Regular B Y x →
      ∀ᵐ v : Fields r ∂volume, (x+B v,Y x) ∉ N := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (Fields n × Fields r)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let F (q : Fields n × Fields r) := (q.1+B q.2,Y q.1)
  let U := {q : Fields n × Fields r | AnalyticAt ℝ Y q.1 ∧ Regular B Y q.1}
  have hn : volume (F ⁻¹' N ∩ U)=0 := by
    apply PathMonodromy.regular_null _ hN
    rintro ⟨x,v⟩ ⟨ha,hr⟩
    exact extend_strict ha.hasStrictFDerivAt hr v
  rw [Measure.volume_eq_prod] at hn
  filter_upwards [Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.mp hn)] with x hx ha hr
  exact hx.mono fun _ h h' => h ⟨h',ha,hr⟩

/-- A reading or the physical date in slot zero. -/
def pack (g : Fields n → ℝ) (h : Fields n → Fields r) (x : Fields n) : Fields (r+1) :=
  Fin.cons (g x) (h x)

theorem analytic_pack {g : Fields n → ℝ} {h : Fields n → Fields r} {x : Fields n}
    (hg : AnalyticAt ℝ g x) (hh : AnalyticAt ℝ h x) : AnalyticAt ℝ (pack g h) x := by
  apply AnalyticAt.pi
  intro i
  cases i using Fin.cases with
  | zero => simpa only [pack,Fin.cons_zero] using hg
  | succ i =>
    simp only [pack,Fin.cons_succ]
    exact ((ContinuousLinearMap.proj (R:=ℝ) i).analyticAt _).comp hh

variable {g : Fields n → ℝ} {h : Fields n → Fields r} {x : Fields n}

theorem pack_deriv (hg : AnalyticAt ℝ g x) (hh : AnalyticAt ℝ h x) (d : Fields n) :
    fderiv ℝ (pack g h) x d = Fin.cons (fderiv ℝ g x d) (fderiv ℝ h x d) := by
  have hd (i : Fin (r+1)) :
      HasFDerivAt (fun u => pack g h u i)
        ((ContinuousLinearMap.proj i).comp (fderiv ℝ (pack g h) x)) x :=
    (ContinuousLinearMap.proj i).hasFDerivAt.comp x (analytic_pack hg hh).differentiableAt.hasFDerivAt
  funext i
  cases i using Fin.cases with
  | zero =>
    have he := hd 0
    change HasFDerivAt g _ x at he
    rw [Fin.cons_zero]
    exact DFunLike.congr_fun (he.unique hg.differentiableAt.hasFDerivAt) d
  | succ i =>
    have hi := hd i.succ
    simp only [pack,Fin.cons_succ] at hi
    rw [Fin.cons_succ]
    exact DFunLike.congr_fun (hi.unique
      ((ContinuousLinearMap.proj i).hasFDerivAt.comp x hh.differentiableAt.hasFDerivAt)) d

def direction (r : ℕ) : Fields (r+1) := Pi.single 0 1

private theorem pack_zero (t : ℝ) (v : Fields r) :
    (Fin.cons t v : Fields (r+1))=0 ↔ t=0 ∧ v=0 := by
  constructor
  · intro hh
    constructor
    · simpa only [Fin.cons_zero,Pi.zero_apply] using congrFun hh 0
    · funext i
      simpa only [Fin.cons_succ,Pi.zero_apply] using congrFun hh i.succ
  rintro ⟨rfl,rfl⟩
  funext i
  cases i using Fin.cases <;> simp

variable {u : Fields n → ℝ} {C : Fields (r+1) →L[ℝ] Fields n}

/-- The determinant after replacing the first reading by g is
nonzero precisely when g changes along the remaining direction. -/
theorem exchange_regular {v : Fields (r+1)}
    (hu : AnalyticAt ℝ u x) (hh : AnalyticAt ℝ h x) (hg : AnalyticAt ℝ g x)
    (hr : Regular C (pack u h) x)
    (hv : fderiv ℝ (pack u h) x (C v)=direction r) :
    Regular C (pack g h) x ↔ fderiv ℝ g x (C v) ≠ 0 := by
  rw [pack_deriv hu hh] at hv
  have hv₀ : fderiv ℝ u x (C v)=1 := by
    simpa only [Fin.cons_zero,direction,Pi.single_eq_same] using congrFun hv 0
  have hvh : fderiv ℝ h x (C v)=0 := by
    funext i
    simpa only [Fin.cons_succ,direction,Pi.single_eq_of_ne (Fin.succ_ne_zero i),
      Pi.zero_apply] using congrFun hv i.succ
  have hker (f : Fields n → ℝ) (hf : AnalyticAt ℝ f x) :
      Regular C (pack f h) x ↔ ∀ y, fderiv ℝ f x (C y)=0 → fderiv ℝ h x (C y)=0 → y=0 := by
    rw [Regular,injective_iff_map_eq_zero]
    simp only [ContinuousLinearMap.comp_apply,pack_deriv hf hh,pack_zero,and_imp]
  rw [hker _ hg]
  rw [hker _ hu] at hr
  constructor
  · intro hk hz
    have h0 := hk v hz hvh
    rw [h0,map_zero,map_zero] at hv₀
    exact zero_ne_one hv₀
  intro hn y hy hy'
  let a := fderiv ℝ u x (C y)
  have he : y=a • v := by
    apply sub_eq_zero.mp
    apply hr
    · rw [map_sub,map_smul,map_sub,map_smul,hv₀,smul_eq_mul,mul_one,sub_self]
    · rw [map_sub,map_smul,map_sub,map_smul,hvh,hy',smul_zero,sub_zero]
  rw [he,map_smul,map_smul,smul_eq_mul] at hy
  have ha := (mul_eq_zero.mp hy).resolve_right hn
  rwa [ha,zero_smul] at he

def line (x d : Fields r) (t : ℝ) := x+t • d

theorem line_deriv (x d : Fields r) : HasDerivAt (line x d) d 0 := by
  simpa only [line,one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x

/-- Differentiating the inverse chart along its first axis tests
every possible replacement of the first reading. -/
theorem inverse_axis {p : Fields n} {V : Fields (r+1) → Fields (r+1)} {w : Fields (r+1)}
    (hV : AnalyticAt ℝ V w) (hu : AnalyticAt ℝ u (p+C (V w)))
    (hh : AnalyticAt ℝ h (p+C (V w))) (hg : AnalyticAt ℝ g (p+C (V w)))
    (hr : Regular C (pack u h) (p+C (V w)))
    (hi : ∀ᶠ q in 𝓝 w, pack u h (p+C (V q))=q) :
    Regular C (pack g h) (p+C (V w)) ↔
      deriv (fun t => g (p+C (V (line w (direction r) t)))) 0 ≠ 0 := by
  let d := direction r
  let z := line w d
  let v := fderiv ℝ V w d
  let W (t : ℝ) := p+C (V (z t))
  have hz : HasDerivAt z d 0 := line_deriv w d
  have h0 : w=z 0 := by simp [z,line]
  have hW : HasDerivAt W (C v) 0 :=
    (C.hasFDerivAt.comp_hasDerivAt 0
      (hV.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hz h0)).const_add p
  have he : p+C (V w) = W 0 := by unfold W; rw [←h0]
  have hY := (analytic_pack hu hh).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hW he
  have ht : Tendsto z (𝓝 0) (𝓝 w) := h0.symm ▸ hz.continuousAt.tendsto
  have hv : fderiv ℝ (pack u h) (p+C (V w)) (C v)=d :=
    hY.unique (hz.congr_of_eventuallyEq (ht.eventually hi))
  have hd := hg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hW he
  exact (exchange_regular hu hh hg hr hv).trans (by rw [←hd.deriv]; rfl)

#print axioms inverse_axis
#print axioms ae_regular_test
#print axioms pack_deriv
end
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers
