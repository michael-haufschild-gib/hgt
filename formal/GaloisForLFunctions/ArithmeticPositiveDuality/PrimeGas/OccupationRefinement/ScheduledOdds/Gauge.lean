import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration.Thermal
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PerfectTimes.Instrument

/-! # What equal one-particle odds imply for a whole splitting instrument -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ScheduledOdds

open ModeCapacities PacketReadout PacketCalibration

private theorem profile_agree {u v : ℕ → ℝ} (agree : ∀ p : Nat.Primes, u p.val = v p.val)
    (n : ℕ) : profile u n = profile v n := by
  change (if n = 0 then 0 else ∏ p ∈ n.primeFactors, divided (u p) (n.factorization p)) =
    (if n = 0 then 0 else ∏ p ∈ n.primeFactors, divided (v p) (n.factorization p))
  split
  · rfl
  · exact Finset.prod_congr rfl (fun p hp => congrArg (fun z => divided z (n.factorization p))
      (agree ⟨p,Nat.prime_of_mem_primeFactors hp⟩))

/-- With independent particle grouping, one odds ratio at each prime fixes the probabilities
of every composite branch. The common change of capacity units can vary with the prime. -/
theorem branch_of_odds (A : Response) (law : rationalLaw A) {u v : ℕ → ℝ}
    (hu : positive u) (hv : positive v)
    (odds : ∀ p : Nat.Primes, W A (u p.val / v p.val) = u p.val / v p.val) (a b : ℕ+) :
    ‖device A u v a b‖ ^ 2 = branch u v a.val b.val := by
  let g (n : ℕ) := W A (v n) / v n
  have hg : positive g := fun p => div_pos (W_pos A (hv p)) (hv p)
  have em (p : Nat.Primes) : capacity A u p.val = (g*u) p.val := by
    have eqn := odds p
    rw [W_div A (hu p) (hv p)] at eqn
    have cross := (div_eq_div_iff (W_pos A (hv p)).ne' (hv p).ne').mp eqn
    change W A (u p.val) = (W A (v p.val) / v p.val) * u p.val
    calc
      _ = (u p.val * W A (v p.val)) / v p.val := (eq_div_iff (hv p).ne').mpr cross
      _ = _ := by ring
  have st (p : Nat.Primes) : capacity A v p.val = (g*v) p.val :=
    (div_mul_cancel₀ _ (hv p).ne').symm
  have both (p : Nat.Primes) : (capacity A u + capacity A v) p.val = (g*u + g*v) p.val :=
    congrArg₂ (· + ·) (em p) (st p)
  calc
    _ = branch (capacity A u) (capacity A v) a.val b.val := all_branches A law hu hv a b
    _ = branch (g*u) (g*v) a.val b.val := by
      simp only [branch, profile_agree em, profile_agree st, profile_agree both]
    _ = _ := branch_rescale g u v hg a b

theorem reading_iff_fixed (A : Response) (p : Nat.Primes) (t : Duration) :
    reading A p t = survive t.val p.val ↔ logAction A (logOdds p t) = logOdds p t := by
  rw [reading_from_action, ← ordinary_reading p t]
  exact probability_anti.injective.eq_iff

theorem prime_weight (p : Nat.Primes) (t : ℝ) :
    NormalizedTrace.boltzmann t (SquareTest.rayState p 1) = survive t p.val := by
  change Real.exp (-t * Real.log ((p.val^1 : ℕ) : ℝ)) = Real.exp (-t * Real.log (p.val : ℝ))
  rw [pow_one]

theorem reading_of_agrees {A : Response} {t : Duration} (same : agreesAt A t) (p : Nat.Primes) :
    reading A p t = survive t.val p.val :=
  (matched_population same (SquareTest.rayState p 1)).trans (prime_weight p t.val)

private theorem device_real (T : ℝ →ₗ[ℚ] ℝ) (u v : ℕ → ℝ) (a b : ℕ+) :
    ∃ x : ℝ, 0 ≤ x ∧ device (fromAction T) u v a b = (x : ℂ) := by
  let g := (Real.sqrt (LossChannel.mass (UniversalResponse.routing (fromAction T).val u v) (a*b)))⁻¹
  let c := Real.exp (T (Real.log (branch u v a.val b.val))/2)
  exact ⟨g*c, mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le,
    (Complex.ofReal_mul g c).symm⟩

private theorem kernel_real (u v : ℕ → ℝ) (a b : ℕ+) :
    ∃ y : ℝ, 0 ≤ y ∧ kernel squareRoot.val u v a b = (y : ℂ) := by
  let d := Real.log (branch u v a.val b.val)
  refine ⟨Real.exp (d/2), (Real.exp_pos _).le, ?_⟩
  change Complex.exp ((1/2 : ℂ) * (d : ℂ)) = _
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- Choosing positive real amplitudes realizes equality of the full maps from equality
of the squared coefficients. This allows the column factors to differ before normalization. -/
theorem agrees_of_fixed_odds (T : ℝ →ₗ[ℚ] ℝ) (law : rationalLaw (fromAction T)) (t : Duration)
    (fixed : ∀ p, T (logOdds p t) = logOdds p t) : agreesAt (fromAction T) t := by
  let u := emit t.val
  let v := survive t.val
  have hu : positive u := emit_pos t.property
  have hv : positive v := survive_pos _
  have odds (p : Nat.Primes) : W (fromAction T) (u p.val / v p.val) = u p.val / v p.val := by
    have pos := div_pos (hu p) (hv p)
    rw [weight_from_linear T pos, show T (Real.log (u p.val / v p.val)) = Real.log (u p.val / v p.val) from fixed p, Real.exp_log pos]
  have coeff (a b : ℕ+) : device (fromAction T) u v a b = kernel squareRoot.val u v a b := by
    have h₁ := branch_of_odds _ law hu hv odds a b
    have h₂ := kernel_norm squareRoot.val hu hv a b
    rw [squareRoot.property, show (2 : ℝ)*(1/2)=1 by norm_num, Real.rpow_one] at h₂
    obtain ⟨x, hx, left⟩ := device_real T u v a b
    obtain ⟨y, hy, right⟩ := kernel_real u v a b
    have eqn := h₁.trans h₂.symm
    rw [left, right, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hx, Real.norm_of_nonneg hy] at eqn
    exact left.trans ((congrArg Complex.ofReal ((sq_eq_sq₀ hx hy).mp eqn)).trans right.symm)
  apply LinearIsometry.ext
  intro f
  apply lp.ext
  funext d
  rw [time_apply, ModeCapacities.instrument_apply]
  exact congrArg (· * f (d.1*d.2)) (coeff d.1 d.2)

#print axioms branch_of_odds
#print axioms agrees_of_fixed_odds

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ScheduledOdds
