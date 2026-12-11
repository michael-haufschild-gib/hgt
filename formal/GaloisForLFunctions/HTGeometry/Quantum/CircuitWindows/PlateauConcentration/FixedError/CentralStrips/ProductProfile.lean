import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.FixedError.CentralStrips.OneCoordinate
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # One-sided product isoperimetry at square-root dimension scale -/

open MeasureTheory Set Filter
namespace GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError.CentralStrips
noncomputable section

private theorem norm_pair (a b : ℝ) :
    ‖(a:ℂ)+(b:ℂ)*Complex.I‖=Real.sqrt (a^2+b^2) := by
  rw [Complex.norm_def,Complex.normSq_apply]
  simp [pow_two]

private theorem rms_triangle {X : Type*} [MeasurableSpace X] (μ : Measure X) {a b : X→ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) :
    Real.sqrt ((∫ x, a x ∂μ)^2+(∫ x, b x ∂μ)^2) ≤ ∫ x, Real.sqrt ((a x)^2+(b x)^2) ∂μ := by
  let z (x : X) : ℂ := (a x:ℂ)+(b x:ℂ)*Complex.I
  have hi : (∫ x, z x ∂μ)=Complex.ofReal (∫ x, a x ∂μ)+Complex.ofReal (∫ x, b x ∂μ)*Complex.I := by
    dsimp only [z]
    rw [integral_add ha.ofReal (hb.ofReal.mul_const _),integral_mul_const]
    exact congrArg₂ (fun u v : ℂ => u+v*Complex.I) (integral_complex_ofReal (f:=a)) (integral_complex_ofReal (f:=b))
  have h := norm_integral_le_integral_norm z (μ:=μ)
  rw [hi,norm_pair] at h
  simpa only [z,norm_pair] using h

/-- One integrated coordinate adds exactly one squared oscillation to the
Euclidean energy. -/
private theorem line_step {X : Type*} [MeasurableSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ] (d : ℕ) {f g : X→ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hb : ∀ x, 0≤g x ∧ g x≤f x ∧ f x≤1) (hchange : ∀ x y, f x-f y≤g x) :
    energy d (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ ∫ x, energy (d+1) (f x) (g x) ∂μ := by
  have hi : Integrable f μ := Integrable.of_mem_Icc 0 1 hf.aemeasurable
    (Eventually.of_forall fun x => ⟨(hb x).1.trans (hb x).2.1,(hb x).2.2⟩)
  have hj : Integrable g μ := Integrable.of_mem_Icc 0 1 hg.aemeasurable
    (Eventually.of_forall fun x => ⟨(hb x).1,(hb x).2.1.trans (hb x).2.2⟩)
  have hm : (∫ x, f x ∂μ)∈Icc (0:ℝ) 1 := ⟨integral_nonneg fun x => (hb x).1.trans (hb x).2.1,by
    simpa only [integral_const,probReal_univ,one_smul] using integral_mono hi (integrable_const (1:ℝ)) (fun x => (hb x).2.2)⟩
  have hp := line_profile μ hf hg hb hchange
  have he := rms_triangle μ (energy_integrable μ 1 hf hg hb) (hj.const_mul (Real.sqrt d))
  rw [integral_const_mul] at he
  have hsq (z : ℝ) : (Real.sqrt d*z)^2=(d:ℝ)*z^2 := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg d)]
  rw [hsq] at he
  have hstep : energy d (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤
      Real.sqrt ((∫ x, energy 1 (f x) (g x) ∂μ)^2+(d:ℝ)*(∫ x, g x ∂μ)^2) :=
    Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (profile_nonneg hm) hp 2) le_rfl)
  refine (hstep.trans he).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with x
  have hunit : (energy 1 (f x) (g x))^2 = (profile (f x))^2+(g x)^2 := by
    rw [energy,Real.sq_sqrt (by positivity)]
    norm_num
  rw [hsq,hunit,energy,Nat.cast_succ]
  congr 1
  ring

/-- If changing any one input lowers f by at most g at the old point,
the boundary of the product is controlled with a square-root dimension
factor. No coordinate regularity beyond measurability is required. -/
theorem product_profile {X : Type*} [MeasurableSpace X] [Nonempty X] (μ : Measure X)
    [IsProbabilityMeasure μ] (d : ℕ) (f g : (Fin d→X)→ℝ) (hf : Measurable f) (hg : Measurable g)
    (hb : ∀ x, 0≤g x ∧ g x≤f x ∧ f x≤1)
    (hchange : ∀ i : Fin d, ∀ x y, (∀ j, j≠i → x j=y j) → f x-f y≤g x) :
    let ν := Measure.pi (fun _ : Fin d => μ)
    profile (∫ x, f x ∂ν) ≤ ∫ x, energy d (f x) (g x) ∂ν := by
  induction d with
  | zero =>
    intro ν
    let z : Fin 0→X := Fin.elim0
    have hf' : f=fun _ => f z := funext fun x => congrArg f (Subsingleton.elim x z)
    have he : (fun x => energy 0 (f x) (g x))=fun _ => profile (f z) := by
      funext x
      rw [show f x=f z from congrArg f (Subsingleton.elim x z)]
      simp only [energy,Nat.cast_zero,zero_mul,add_zero,Real.sqrt_sq (profile_nonneg
        ⟨(hb z).1.trans (hb z).2.1,(hb z).2.2⟩)]
    rw [he,show (∫ x, f x ∂ν)=f z by conv_lhs => rw [hf']; simp]
    simp
  | succ d ih =>
    intro ρ
    let ν := Measure.pi (fun _ : Fin d => μ)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => X) 0
    have he : MeasurePreserving e ρ (μ.prod ν) := measurePreserving_piFinSuccAbove _ _
    let F (p : X × (Fin d→X)) := f (e.symm p)
    let G (p : X × (Fin d→X)) := g (e.symm p)
    have hF : Measurable F := hf.comp e.symm.measurable
    have hG : Measurable G := hg.comp e.symm.measurable
    have hFG p : 0≤G p ∧ G p≤F p ∧ F p≤1 := hb _
    have hs (x : X) (y : Fin d→X) : e.symm (x,y)=Fin.cons x y := by
      simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
    let A (y : Fin d→X) := ∫ x, F (x,y) ∂μ
    let B (y : Fin d→X) := ∫ x, G (x,y) ∂μ
    have hA : Measurable A := hF.stronglyMeasurable.integral_prod_left'.measurable
    have hB : Measurable B := hG.stronglyMeasurable.integral_prod_left'.measurable
    have hm (y : Fin d→X) : Measurable (fun x => F (x,y)) := hF.comp (measurable_id.prodMk measurable_const)
    have hn (y : Fin d→X) : Measurable (fun x => G (x,y)) := hG.comp (measurable_id.prodMk measurable_const)
    have hi y : Integrable (fun x => F (x,y)) μ := Integrable.of_mem_Icc 0 1 (hm y).aemeasurable
      (Eventually.of_forall fun x => ⟨(hFG (x,y)).1.trans (hFG (x,y)).2.1,(hFG (x,y)).2.2⟩)
    have hj y : Integrable (fun x => G (x,y)) μ := Integrable.of_mem_Icc 0 1 (hn y).aemeasurable
      (Eventually.of_forall fun x => ⟨(hFG (x,y)).1,(hFG (x,y)).2.1.trans (hFG (x,y)).2.2⟩)
    have hAB y : 0≤B y ∧ B y≤A y ∧ A y≤1 := ⟨integral_nonneg fun x => (hFG (x,y)).1,
      integral_mono (hj y) (hi y) (fun x => (hFG (x,y)).2.1),by
        simpa only [integral_const,probReal_univ,one_smul] using
          integral_mono (hi y) (integrable_const (1:ℝ)) (fun x => (hFG (x,y)).2.2)⟩
    have hdiff i y z (hyz : ∀ j : Fin d, j≠i→y j=z j) : A y-A z≤B y := by
      change (∫ x, F (x,y) ∂μ)-(∫ x, F (x,z) ∂μ) ≤ _
      rw [←integral_sub (hi y) (hi z)]
      apply integral_mono ((hi y).sub (hi z)) (hj y)
      intro x
      apply hchange i.succ
      rw [hs,hs]
      intro j
      refine Fin.cases (fun _ => rfl) (fun k hne => ?_) j
      simpa only [Fin.cons_succ] using hyz k (fun hk => hne (congrArg Fin.succ hk))
    have hpoint y : energy d (A y) (B y) ≤ ∫ x, energy (d+1) (F (x,y)) (G (x,y)) ∂μ := by
      apply line_step μ d (hm y) (hn y) (fun x => hFG (x,y))
      intro x z
      apply hchange 0
      rw [hs,hs]
      intro j
      exact Fin.cases (fun h => (h rfl).elim) (fun _ _ => rfl) j
    have hIE := energy_integrable (μ.prod ν) (d+1) hF hG hFG
    have hIF : Integrable F (μ.prod ν) := Integrable.of_mem_Icc 0 1 hF.aemeasurable
      (Eventually.of_forall fun p => ⟨(hFG p).1.trans (hFG p).2.1,(hFG p).2.2⟩)
    have hmean : (∫ y, A y ∂ν)=∫ x, f x ∂ρ := (integral_prod_symm F hIF).symm.trans (he.symm.integral_comp' f)
    have heval : (∫ y, ∫ x, energy (d+1) (F (x,y)) (G (x,y)) ∂μ ∂ν) =
        ∫ x, energy (d+1) (f x) (g x) ∂ρ :=
      (integral_prod_symm _ hIE).symm.trans (he.symm.integral_comp' (fun x => energy (d+1) (f x) (g x)))
    rw [←hmean,←heval]
    exact (ih A B hA hB hAB hdiff).trans (integral_mono (energy_integrable ν d hA hB hAB) hIE.integral_prod_right hpoint)

#print axioms product_profile
end
end GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError.CentralStrips
