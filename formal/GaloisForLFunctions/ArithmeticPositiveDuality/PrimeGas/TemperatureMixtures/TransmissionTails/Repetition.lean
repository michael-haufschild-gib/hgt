import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails.PairTails

/-! # Restoring the critical-line test after independent repetitions -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails
open SpectralEdge

/-- Divide the two summation orders by the number of independent measurements. -/
def adjusted (μ : Law) (m : ℕ) (s : ℂ) (p : ℕ+) : Prop :=
  (Summable fun k : ℕ => (outputMass μ s (p^k))^((m:ℝ)⁻¹)) ∧
  ¬Summable (fun k : ℕ => (outputMass μ s (p^k))^((m:ℝ)⁻¹/2))

/-- Every real order rescales inversely to the number of independent transmissions. -/
theorem repeated_order (μ : Law) (m : ℕ) (hm : 0 < m) (s : ℂ) (n : ℕ+) (t : ℝ) :
    (outputMass (repetitions μ m) (stretch m s) n)^(t/(m:ℝ)) = (outputMass μ s n)^t := by
  have nz : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  have nn : 0 ≤ outputMass μ s n := by rw [outputMass_eq]; exact sq_nonneg _
  rw [repeated_mass,← Real.rpow_natCast,← Real.rpow_mul nn,mul_comm (m:ℝ),div_mul_cancel₀ _ nz]

theorem adjusted_stretch (μ : Law) (m : ℕ) (hm : 0 < m) (s : ℂ) (p : ℕ+) :
    adjusted (repetitions μ m) m (stretch m s) p ↔ detects μ s p := by
  have one (n : ℕ+) := repeated_order μ m hm s n 1
  have half (n : ℕ+) := repeated_order μ m hm s n (1/2)
  simp only [one_div,Real.rpow_one] at one
  have exp_eq : (1/2:ℝ)/(m:ℝ) = (m:ℝ)⁻¹/2 := by ring
  simp only [exp_eq,← Real.sqrt_eq_rpow] at half
  simp only [adjusted,detects,one,half]

private theorem stretch_line (s : ℂ) {m : ℕ} (hm : 0 < m) : (stretch m s).re=1/2 ↔ s.re=1/2 := by
  have nz : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  rw [stretch_re]
  constructor
  · intro eqn
    have prod : (m:ℝ)*(s.re-1/2)=0 := by linarith only [eqn]
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left nz)
  · intro line
    rw [line,sub_self,mul_zero,add_zero]

/-- All and only the original successful attenuation laws remain successful, for every positive
number of repetitions, after dividing the two measurement orders by that number. -/
theorem recovery_iff (μ : Law) (m : ℕ) (hm : 0 < m) (p : ℕ+) (hp : 2≤p) :
    (∀ s : ℂ, adjusted (repetitions μ m) m s p ↔
      ∃ V : Gas →ₗᵢ[ℂ] PairGas, ∀ f x, V f x=split s f x) ↔ tailTest μ := by
  rw [← detects_isometry_iff μ p hp]
  simp only [split_isometric_iff]
  constructor
  · intro all s
    exact (adjusted_stretch μ m hm s p).symm.trans ((all _).trans (stretch_line s hm))
  · intro all z
    obtain ⟨s,rfl⟩ := stretch_onto hm z
    exact (adjusted_stretch μ m hm s p).trans ((all s).trans (stretch_line s hm).symm)

private theorem twice_mass (μ : Law) (s : ℂ) (n : ℕ+) :
    outputMass (repetitions μ 2) s n = outputMass (compose μ μ) s n := by
  rw [outputMass_eq,outputMass_eq]
  change (weight (repetitions μ 2) n * Real.exp _)^2 = (moment (compose μ μ) (exponent n) * Real.exp _)^2
  rw [repeated_weight,compose_moment _ _ (exponent_nonneg n),sq (weight μ n)]
  rfl

/-- For the same two measurements in series the old orders never distinguish the line,
and the new orders distinguish it exactly at isometry. -/
theorem two_measurements (μ : Law) (h : tailTest μ) (p : ℕ+) (hp : 2≤p) (s : ℂ) :
    ¬detects (repetitions μ 2) s p ∧ (adjusted (repetitions μ 2) 2 s p ↔ s.re=1/2) := by
  constructor
  · simpa only [detects,twice_mass] using pair_loses_test h h s p hp
  · simpa only [split_isometric_iff] using (recovery_iff μ 2 (by decide) p hp).mpr h s

#print axioms repeated_order
#print axioms recovery_iff
#print axioms two_measurements
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails
