import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination

/-! # Two readings on a circle of Hamiltonian coefficients -/

open MeasureTheory Set Real Filter
namespace GaloisForLFunctions.HTGeometry.PrescribedTimes.HiddenAngle
noncomputable section

abbrev Coeff (m : ℕ) := Fin m → ℝ

/-- A single hidden angle is shared by every coupling in the prefix. -/
def reading {m : ℕ} (u : ℝ) (p : Coeff m × Coeff m) : Coeff m :=
  cos u • p.1 + sin u • p.2

theorem measurable_reading (m : ℕ) :
    Measurable (fun z : ℝ × (Coeff m × Coeff m) => reading z.1 z.2) :=
  ((continuous_cos.comp continuous_fst).smul (continuous_fst.comp continuous_snd) |>.add
    ((continuous_sin.comp continuous_fst).smul (continuous_snd.comp continuous_snd))).measurable

/-- A nonzero level of an inverse-homogeneous clock has zero volume.
On each positive ray at most one dilation produces that level. -/
theorem scale_clock_no_atom {m : ℕ} (f : Coeff m → ℝ) (hf : Measurable f)
    (hs : ∀ a>0, ∀ x, a*f (a • x)=f x) {c : ℝ} (hc : c≠0) :
    ∀ᵐ x ∂(volume : Measure (Coeff m)), f x≠c := by
  have hm : MeasurableSet {z : Coeff m × ℝ | 0<z.2 → f (z.2 • z.1)≠c} :=
    (measurableSet_lt measurable_const measurable_snd).imp
      (measurableSet_eq_fun (hf.comp (measurable_snd.smul measurable_fst)) measurable_const).compl
  have hr : ∀ᵐ x ∂(volume : Measure (Coeff m)), ∀ᵐ a ∂(volume : Measure ℝ),
      0<a → f (a • x)≠c := by
    filter_upwards with x
    filter_upwards [Measure.ae_ne volume (f x/c)] with a ha hp he
    exact ha ((eq_div_iff hc).mpr (he ▸ hs a hp x))
  obtain ⟨a,ha,hh⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (by norm_num [Real.volume_Ioc] : volume (Ioc (0:ℝ) 1)≠0)
    (ae_restrict_of_ae ((Measure.ae_ae_comm hm).mp hr))
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Coeff m))
    (inv_ne_zero ha.1.ne')).ae hh] with x hx
  simpa only [smul_smul,mul_inv_cancel₀ ha.1.ne',one_smul] using hx ha.1

/-- At angles distinct modulo π the two readings together are nonsingular. -/
theorem pair_reading_null {m : ℕ} {u v : ℝ} (hd : sin (v-u)≠0)
    {S : Set (Coeff m × Coeff m)} (hS : volume S=0) :
    volume ((fun p => (reading u p, reading v p)) ⁻¹' S)=0 := by
  let L (t : ℝ) : (Coeff m × Coeff m) →ₗ[ℝ] Coeff m :=
    cos t • LinearMap.fst ℝ _ _ + sin t • LinearMap.snd ℝ _ _
  let M := (L u).prod (L v)
  have hdet : cos u*sin v-sin u*cos v≠0 := by
    simpa only [Real.sin_sub,mul_comm (sin v),mul_comm (cos v)] using hd
  have hinj : Function.Injective M := by
    intro p q h
    have coord (i : Fin m) :
        p.1 i=q.1 i ∧ p.2 i=q.2 i := by
      have h₁ : cos u*p.1 i+sin u*p.2 i=cos u*q.1 i+sin u*q.2 i :=
        congrArg (fun w : Coeff m × Coeff m => w.1 i) h
      have h₂ : cos v*p.1 i+sin v*p.2 i=cos v*q.1 i+sin v*q.2 i :=
        congrArg (fun w : Coeff m × Coeff m => w.2 i) h
      have hA : (cos u*sin v-sin u*cos v)*(p.1 i-q.1 i)=0 := by
        linear_combination sin v * h₁ - sin u * h₂
      have hB : (cos u*sin v-sin u*cos v)*(p.2 i-q.2 i)=0 := by
        linear_combination cos u * h₂ - cos v * h₁
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hA).resolve_left hdet),
        sub_eq_zero.mp ((mul_eq_zero.mp hB).resolve_left hdet)⟩
    exact Prod.ext (funext fun i => (coord i).1) (funext fun i => (coord i).2)
  let e := LinearEquiv.ofBijective M ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩
  letI : (volume : Measure (Coeff m × Coeff m)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Coeff m)) (volume : Measure (Coeff m))
  change volume (e ⁻¹' S)=0
  rw [Measure.addHaar_preimage_linearEquiv, hS, mul_zero]

#print axioms scale_clock_no_atom
#print axioms pair_reading_null
end
end GaloisForLFunctions.HTGeometry.PrescribedTimes.HiddenAngle
