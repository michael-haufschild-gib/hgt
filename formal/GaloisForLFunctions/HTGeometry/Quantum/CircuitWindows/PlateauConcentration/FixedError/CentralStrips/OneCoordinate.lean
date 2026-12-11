import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # A one-coordinate variance bound for the boundary of a phase event -/

open MeasureTheory Set Filter
namespace GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError.CentralStrips
noncomputable section

/-- Bernoulli variance at success probability x. -/
def profile (x : ℝ) : ℝ := x*(1-x)

/-- Euclidean energy of a profile and its d coordinate bounds. -/
def energy (d : ℕ) (f g : ℝ) : ℝ := Real.sqrt ((profile f)^2+(d:ℝ)*g^2)

theorem profile_nonneg {f : ℝ} (hf : f∈Icc (0:ℝ) 1) : 0≤profile f :=
  mul_nonneg hf.1 (sub_nonneg.mpr hf.2)

theorem energy_measurable {X : Type*} [MeasurableSpace X] {f g : X→ℝ} (d : ℕ)
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => energy d (f x) (g x) :=
  Real.continuous_sqrt.measurable.comp
    (((hf.mul (measurable_const.sub hf)).pow_const 2).add (measurable_const.mul (hg.pow_const 2)))

theorem energy_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {f g : X→ℝ} (d : ℕ) (hf : Measurable f) (hg : Measurable g)
    (hb : ∀ x, 0≤g x ∧ g x≤f x ∧ f x≤1) : Integrable (fun x => energy d (f x) (g x)) μ := by
  apply Integrable.of_mem_Icc 0 ((d:ℝ)+1) (energy_measurable d hf hg).aemeasurable
  filter_upwards with x
  obtain ⟨hg0,hgf,hf1⟩ := hb x
  have hf0 := hg0.trans hgf
  have hp := profile_nonneg ⟨hf0,hf1⟩
  have hp1 : profile (f x)≤1 := by dsimp [profile]; nlinarith only [sq_nonneg (f x),hf1]
  have hq := pow_le_pow_left₀ hp hp1 2
  have hq' := pow_le_pow_left₀ hg0 (hgf.trans hf1) 2
  refine ⟨Real.sqrt_nonneg _,Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  nlinarith only [hq,mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg d : 0≤(d:ℝ)),(Nat.cast_nonneg d : 0≤(d:ℝ)),sq_nonneg (d:ℝ)]

/-- The infimum controls the variance by the squared one-sided oscillation.
The Bernoulli profile absorbs this square into the two-dimensional energy. -/
theorem line_profile {X : Type*} [MeasurableSpace X] [Nonempty X] (μ : Measure X) [IsProbabilityMeasure μ]
    {f g : X→ℝ} (hf : Measurable f) (hg : Measurable g)
    (hb : ∀ x, 0≤g x ∧ g x≤f x ∧ f x≤1) (hchange : ∀ x y, f x-f y ≤ g x) :
    profile (∫ x, f x ∂μ) ≤ ∫ x, energy 1 (f x) (g x) ∂μ := by
  let m := sInf (range f)
  have hB : BddBelow (range f) := ⟨0,fun _ ⟨x,hx⟩ => hx ▸ (hb x).1.trans (hb x).2.1⟩
  have hm x : m≤f x := csInf_le hB (mem_range_self x)
  have hlo x : f x-g x≤m := le_csInf (range_nonempty f) (by
    rintro _ ⟨y,rfl⟩
    linarith only [hchange x y])
  have hi : Integrable f μ := Integrable.of_mem_Icc 0 1 hf.aemeasurable
    (Eventually.of_forall fun x => ⟨(hb x).1.trans (hb x).2.1,(hb x).2.2⟩)
  have hpoint (x) : (1-2*m)*f x+m^2 ≤ energy 1 (f x) (g x) := by
    obtain ⟨hg0,hgf,hf1⟩ := hb x
    have hf0 := hg0.trans hgf
    have hp := profile_nonneg ⟨hf0,hf1⟩
    have hosc := pow_le_pow_left₀ (sub_nonneg.mpr (hm x)) (show f x-m≤g x by linarith only [hlo x]) 2
    have hsf := pow_le_pow_left₀ hg0 hgf 2
    have hcoef : 2*profile (f x)+(g x)^2 ≤ 1 := by
      dsimp only [profile]
      nlinarith only [hsf,sq_nonneg (1-f x)]
    have hroot : profile (f x)+(g x)^2 ≤ energy 1 (f x) (g x) := by
      simp only [energy,Nat.cast_one,one_mul]
      apply Real.le_sqrt_of_sq_le
      nlinarith only [mul_le_mul_of_nonneg_left hcoef (sq_nonneg (g x))]
    apply le_trans _ hroot
    dsimp only [profile]
    linarith only [hosc]
  have h := integral_mono ((hi.const_mul (1-2*m)).add (integrable_const (m^2))) (energy_integrable μ 1 hf hg hb) hpoint
  change (∫ x, (1-2*m)*f x+m^2 ∂μ) ≤ _ at h
  rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul] at h
  dsimp only [profile]
  nlinarith only [h,sq_nonneg ((∫ x, f x ∂μ)-m)]

#print axioms line_profile
end
end GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError.CentralStrips
