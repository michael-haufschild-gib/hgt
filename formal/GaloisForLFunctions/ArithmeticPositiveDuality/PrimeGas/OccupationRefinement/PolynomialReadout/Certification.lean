import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PolynomialReadout.Localization
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PolynomialReadout.PrimeDirection
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PolynomialReadout.Readings
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ExactMomentTest.Certification

/-! # One nonnegative energy observable determines the side of probability-conserving composition -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PolynomialReadout

open Set EnergyTomography ModeCapacities PacketCalibration NormalizedTrace ExactMomentTest

private def changeAt (s : ℂ) (t : Duration) (n : ℕ+) :=
  (surviving (homogeneous s) t n).val - (ordinary t n).val

private def scale (s : ℂ) := min 1 |2*s.re-1|

private theorem scale_nonneg (s : ℂ) : 0 ≤ scale s := le_min zero_le_one (abs_nonneg _)

/-- A small decrease in inverse temperature absorbs the energy factor in the population bound. -/
private theorem thermal_bound (b : TraceTemperature) (t : Duration) :
    ∃ γ : TraceTemperature, ∃ K : ℝ, 0 < K ∧ ∀ s n,
      boltzmann b.val n * |changeAt s t n| ≤ (K*scale s)*boltzmann γ.val n := by
  let a := (b.val-1)/2
  have ha : 0 < a := half_pos (sub_pos.mpr b.property)
  let γ : TraceTemperature := ⟨b.val-a,by dsimp [a]; linarith only [b.property]⟩
  let K := 2*(1+1/a)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨γ,K,hK,fun s n => ?_⟩
  let x := a*energy n
  have he : 0 ≤ energy n := Real.log_nonneg (by exact_mod_cast n.property)
  have hx : 0 ≤ x := mul_nonneg ha.le he
  have tiny : boltzmann a n ≤ 1 := by
    rw [boltzmann,neg_mul,Real.exp_le_one_iff]
    exact neg_nonpos.mpr hx
  have absorb : boltzmann a n * energy n ≤ 1/a := by
    apply (le_div_iff₀ ha).mpr
    rw [boltzmann,neg_mul,Real.exp_neg]
    change (Real.exp x)⁻¹ * energy n * a ≤ 1
    calc
      _ = x / Real.exp x := by dsimp [x]; ring
      _ ≤ 1 := (div_le_one (Real.exp_pos _)).mpr
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x))
  have bound : boltzmann a n * (2*(1+energy n)) ≤ K := by
    dsimp only [K]; linarith only [tiny,absorb]
  have join : boltzmann b.val n = boltzmann γ.val n * boltzmann a n := by
    rw [←boltzmann_add]; change boltzmann _ n = boltzmann (b.val-a+a) n; rw [sub_add_cancel]
  calc
    _ ≤ boltzmann b.val n * ((2*(1+energy n))*scale s) :=
      mul_le_mul_of_nonneg_left (population_upper s t n) (boltzmann_pos _ _).le
    _ = (boltzmann a n * (2*(1+energy n))) * (scale s * boltzmann γ.val n) := by rw [join]; ring
    _ ≤ K * (scale s * boltzmann γ.val n) :=
      mul_le_mul_of_nonneg_right bound (mul_nonneg (scale_nonneg _) (boltzmann_pos _ _).le)
    _ = _ := (mul_assoc _ _ _).symm

/-- Excess of the observable Q(H)² over its ordinary output expectation from the same preparation. -/
def excess (b : TraceTemperature) (t : Duration) (Q : Polynomial ℝ) (s : ℂ) :=
  reading b (surviving (homogeneous s) t) (Q^2) - reading b (ordinary t) (Q^2)

private theorem oriented_excess (b : TraceTemperature) (t : Duration) (Q : Polynomial ℝ)
    (s : ℂ) (z : ℝ) : HasSum (fun n =>
      z*(boltzmann b.val n*(Q.eval (energy n))^2*changeAt s t n)) (z*excess b t Q s) := by
  have h := ((reading_summable b (surviving (homogeneous s) t) (Q^2)).hasSum.sub
    (reading_summable b (ordinary t) (Q^2)).hasSum).mul_left z
  apply h.congr_fun
  intro n
  simp only [Polynomial.eval_pow,changeAt,mul_sub]

private theorem contribution_bound (b γ : TraceTemperature) (t : Duration) (Q : Polynomial ℝ) (K : ℝ)
    (dom : ∀ s n, boltzmann b.val n * |changeAt s t n| ≤ K*scale s*boltzmann γ.val n)
    (s : ℂ) (z : ℝ) (hz : |z|=1) (n : ℕ+) :
    |z*(boltzmann b.val n*(Q.eval (energy n))^2*changeAt s t n)| ≤
      (K*scale s)*(boltzmann γ.val n*(Q.eval (energy n))^2) := by
  rw [abs_mul,hz,one_mul,abs_mul,abs_mul,abs_of_pos (boltzmann_pos _ _),abs_of_nonneg (sq_nonneg _)]
  calc
    _ = (boltzmann b.val n*|changeAt s t n|)*(Q.eval (energy n))^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (dom s n) (sq_nonneg _)).trans_eq (mul_assoc _ _ _)

/-- Every square-polynomial observable has at most linear error close to the critical line. -/
theorem excess_bound (b : TraceTemperature) (t : Duration) (Q : Polynomial ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, |excess b t Q s| ≤ C*min 1 |2*s.re-1| := by
  obtain ⟨γ,K,hK,dom⟩ := thermal_bound b t
  let S := ∑' n, boltzmann γ.val n*(Q.eval (energy n))^2
  have hS : 0 ≤ S := tsum_nonneg fun n => mul_nonneg (boltzmann_pos _ _).le (sq_nonneg _)
  have nonneg := mul_nonneg hK.le hS
  refine ⟨K*S+1,by linarith only [nonneg],fun s => ?_⟩
  have upper (z : ℝ) (hz : |z|=1) : z*excess b t Q s ≤ (K*S+1)*scale s := by
    have h := oriented_excess b t Q s z
    have g := (square_summable γ Q).hasSum.mul_left (K*scale s)
    have le (n : ℕ+) := (le_abs_self _).trans (contribution_bound b γ t Q K dom s z hz n)
    have total := h.summable.tsum_le_tsum le g.summable
    rw [h.tsum_eq,g.tsum_eq] at total
    change _ ≤ (K*scale s)*S at total
    linarith only [total,scale_nonneg s]
  have pos := upper 1 (by norm_num)
  have neg := upper (-1) (by norm_num)
  change |excess b t Q s| ≤ (K*S+1)*scale s
  exact abs_le.mpr ⟨by linarith only [neg],by simpa only [one_mul] using pos⟩

/-- The polynomial and its orientation are common to all exponents at fixed temperature and time. -/
theorem single_readout (b : TraceTemperature) (t : Duration) :
    ∃ Q : Polynomial ℝ, ∃ κ : ℝ, 0 < κ ∧
      Q.eval (energy (primeState t)) = 1 ∧ ∀ s : ℂ,
        κ * min 1 |2*s.re-1| ≤ side (2*s.re) * orientation t * excess b t Q s ∧
        (excess b t Q s = 0 ↔ s.re=1/2) := by
  classical
  obtain ⟨γ,K,hK,dom⟩ := thermal_bound b t
  obtain ⟨d,hd,prime⟩ := prime_direction t
  let p := primeState t
  let κ := boltzmann b.val p*d/2
  have hκ : 0 < κ := half_pos (mul_pos (boltzmann_pos _ _) hd)
  obtain ⟨Q,hQ,leak⟩ := isolate γ p ⟨κ/K,div_pos hκ hK⟩
  have noise : K*leakage γ p Q ≤ κ := by
    have h := (lt_div_iff₀ hK).mp leak
    linarith only [h]
  refine ⟨Q,κ,hκ,hQ,fun s => ?_⟩
  let z := side (2*s.re)*orientation t
  let e := fun n : ℕ+ => z*(boltzmann b.val n*(Q.eval (energy n))^2*changeAt s t n)
  have hz : |z|=1 := by rw [abs_mul,abs_side,abs_orientation,one_mul]
  have he : HasSum e (z*excess b t Q s) := oriented_excess b t Q s z
  let loss := fun n : ℕ+ => if n=p then 0 else boltzmann γ.val n*(Q.eval (energy n))^2
  have hs := (off_atom_summable γ p Q).hasSum.mul_left (K*scale s)
  let atom := fun n : ℕ+ => if n=p then boltzmann b.val p*d*scale s else 0
  have ha : HasSum atom (boltzmann b.val p*d*scale s) := hasSum_ite_eq _ _
  have bound (n) : atom n ≤ e n + (K*scale s)*loss n := by
    by_cases eqn : n=p
    · subst n
      simp only [atom,loss,if_pos rfl,mul_zero,add_zero,e,hQ,one_pow,mul_one]
      calc
        _ = boltzmann b.val p*(d*scale s) := mul_assoc _ _ _
        _ ≤ boltzmann b.val p*(z*changeAt s t p) :=
          mul_le_mul_of_nonneg_left (prime s) (boltzmann_pos _ _).le
        _ = _ := by ring
    · simp only [atom,loss,if_neg eqn]
      have ab : |e n| ≤ (K*scale s)*(boltzmann γ.val n*(Q.eval (energy n))^2) :=
        contribution_bound b γ t Q K dom s z hz n
      linarith only [neg_abs_le (e n),ab]
  have total : boltzmann b.val p*d*scale s ≤ z*excess b t Q s + (K*scale s)*leakage γ p Q := by
    rw [leakage,←ha.tsum_eq,←(he.add hs).tsum_eq]
    exact ha.summable.tsum_le_tsum bound (he.summable.add hs.summable)
  have lower : κ*scale s ≤ z*excess b t Q s := by
    have carry := mul_le_mul_of_nonneg_right noise (scale_nonneg s)
    change K*leakage γ p Q*scale s ≤ boltzmann b.val p*d/2*scale s at carry
    dsimp only [κ]
    linarith only [total,carry]
  refine ⟨lower,?_,?_⟩
  · intro vanish
    rw [vanish,mul_zero] at lower
    by_contra off
    have nz : 2*s.re-1 ≠ 0 := fun h => off (by linarith only [h])
    exact (mul_pos hκ (lt_min zero_lt_one (abs_pos.mpr nz))).not_ge lower
  · intro line
    have same : surviving (homogeneous s) t = ordinary t :=
      funext fun n => Subtype.ext (born_population _ ((homogeneous_born_iff s).mpr line) t n)
    rw [excess,same,sub_self]

#print axioms excess_bound
#print axioms single_readout

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PolynomialReadout
