import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.EnergyTomography.Recovery

/-! # Finite detection of a signed change of populations on its own scale -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ExactMomentTest

open Set EnergyTomography NormalizedTrace

private def margin (b : TraceTemperature) := (b.val-1)/2

private theorem margin_pos (b : TraceTemperature) : 0 < margin b :=
  half_pos (sub_pos.mpr b.property)

private def warmer (b : TraceTemperature) : TraceTemperature :=
  ⟨b.val-margin b,by unfold margin; linarith only [b.property]⟩

private def gain (b : TraceTemperature) := margin b / 2

private theorem gain_pos (b : TraceTemperature) : 0 < gain b := half_pos (margin_pos b)

private def damping (b : TraceTemperature) (n : ℕ+) := gain b * boltzmann (margin b) n

private theorem damp_pos (b : TraceTemperature) (n : ℕ+) : 0 < damping b n :=
  mul_pos (gain_pos b) (boltzmann_pos _ _)

/-- The excess inverse temperature absorbs one logarithm of the state label. -/
private theorem damp_bound (b : TraceTemperature) (n : ℕ+) : damping b n * (2*energy n) ≤ 1 := by
  let x := margin b * energy n
  have h : x ≤ Real.exp x := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)
  have amount : damping b n * (2*energy n) = x / Real.exp x := by
    rw [damping,gain,boltzmann,neg_mul,Real.exp_neg,div_eq_mul_inv]
    dsimp only [x]
    ring
  rw [amount]
  exact (div_le_one (Real.exp_pos _)).mpr h

private theorem weighted_damping (b : TraceTemperature) (k : ℕ) (n : ℕ+) :
    EnergyTomography.weight (warmer b) k n * damping b n = gain b * EnergyTomography.weight b k n := by
  have join : boltzmann (warmer b).val n * boltzmann (margin b) n = boltzmann b.val n := by
    rw [←boltzmann_add]
    change boltzmann (b.val-margin b+margin b) n = _
    rw [sub_add_cancel]
  unfold EnergyTomography.weight damping
  rw [←join]
  ring

private theorem difference (b : TraceTemperature) (u v : Population) (k : ℕ) :
    moment b u k - moment b v k = ∑' n, EnergyTomography.weight b k n * ((u n).val-(v n).val) := by
  simp only [moment]
  rw [←(moment_summable b u k).tsum_sub (moment_summable b v k)]
  exact tsum_congr fun n => (mul_sub _ _ _).symm

/-- A change of order d at any one state forces a moment change of order d whenever
all populations differ by at most two times their energy times d. -/
theorem scaled_recovery (b : TraceTemperature) (m : ℕ+) (ε : Ioi (0:ℝ)) :
    ∃ N : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ u v : Population, ∀ d : ℝ, 0 < d →
      (∀ n, |(u n).val - (v n).val| ≤ (2*energy n)*d) →
      ε.val*d ≤ |(u m).val - (v m).val| →
      ∃ k ≤ N, κ*d ≤ |moment b u k - moment b v k| := by
  let threshold := damping b m * ε.val
  have positive : 0 < threshold := mul_pos (damp_pos b m) ε.property
  obtain ⟨N,η,pos,recover⟩ := finite_recovery (warmer b) m ⟨threshold,positive⟩
  refine ⟨N,η/gain b,div_pos pos (gain_pos b),?_⟩
  intro u v d hd shell prime
  let z (n : ℕ+) := damping b n * ((u n).val-(v n).val) / d
  have magnitude (n : ℕ+) : |z n| = damping b n * |(u n).val-(v n).val| / d := by
    dsimp only [z]
    rw [abs_div,abs_of_pos hd,abs_mul,abs_of_pos (damp_pos _ _)]
  have bound (n : ℕ+) : |z n| ≤ 1 := by
    rw [magnitude,div_le_one hd]
    calc
      _ ≤ damping b n * ((2*energy n)*d) := mul_le_mul_of_nonneg_left (shell n) (damp_pos _ _).le
      _ ≤ d := by rw [←mul_assoc]; exact mul_le_of_le_one_left hd.le (damp_bound _ _)
  let plus : Population := fun n => ⟨(1+z n)/2,by
    have h := abs_le.mp (bound n)
    exact ⟨by linarith only [h.1],by linarith only [h.2]⟩⟩
  let minus : Population := fun n => ⟨(1-z n)/2,by
    have h := abs_le.mp (bound n)
    exact ⟨by linarith only [h.2],by linarith only [h.1]⟩⟩
  have delta (n : ℕ+) : (plus n).val-(minus n).val = z n := by dsimp only [plus,minus]; ring
  have detectable : threshold ≤ |(plus m).val-(minus m).val| := by
    rw [delta,magnitude,le_div_iff₀ hd]
    change damping b m * ε.val * d ≤ _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left prime (damp_pos _ _).le
  have moment_scale (k : ℕ) : moment (warmer b) plus k - moment (warmer b) minus k =
      (gain b / d) * (moment b u k - moment b v k) := by
    rw [difference,difference,←tsum_mul_left]
    apply tsum_congr
    intro n
    rw [delta]
    dsimp only [z]
    calc
      _ = (EnergyTomography.weight (warmer b) k n * damping b n) * ((u n).val-(v n).val) / d := by ring
      _ = _ := by rw [weighted_damping]; ring
  have exists_error : ∃ k ≤ N, η < |moment (warmer b) plus k - moment (warmer b) minus k| := by
    by_contra! h
    exact detectable.not_gt (recover plus minus h)
  obtain ⟨k,hk,sep⟩ := exists_error
  rw [moment_scale,abs_mul,abs_of_pos (div_pos (gain_pos b) hd)] at sep
  refine ⟨k,hk,?_⟩
  calc
    (η/gain b)*d = (d/gain b)*η := by ring
    _ ≤ (d/gain b)*((gain b/d)*|moment b u k-moment b v k|) :=
      mul_le_mul_of_nonneg_left sep.le (div_pos hd (gain_pos _)).le
    _ = _ := by field_simp [hd.ne',(gain_pos b).ne']

#print axioms scaled_recovery

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ExactMomentTest
