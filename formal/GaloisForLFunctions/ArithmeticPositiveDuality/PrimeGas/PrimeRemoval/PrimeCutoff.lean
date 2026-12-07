import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.SignedTrace
import Mathlib.Data.Nat.Prime.Infinite

/-! # Prime cutoffs obstruct convergence of the signed trace above one half -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval
open Filter Topology Finset

private abbrev state (i : ℕ) : ℕ+ := Equiv.pnatEquivNat.symm i

theorem vacuum_coefficient (s z : ℂ) {N : ℕ} (hN : 0 < N) :
    coefficient s z N 0 = 1 := by
  rw [coefficient,if_pos hN,reading_eq s _ hN,window_eq]
  change Complex.exp (-z*((mass _ N - mass _ (N/1) : ℝ):ℂ))=1
  simp

/-- No previous nonvacuum label divides a newly admitted prime. Therefore the same
energy increment applies to every previous nonvacuum coefficient. -/
private theorem old_energy (s : ℂ) {m i : ℕ} (hp : (m+1).Prime) (hi : 0 < i) (him : i < m) :
    reading s (state i) (m+1) = reading s (state i) m + power (-2*s.re) m := by
  have nd : ¬ i+1 ∣ m+1 := by
    intro divides
    rcases (Nat.dvd_prime hp).mp divides with h | h <;> omega
  rw [reading_eq s _ (Nat.succ_pos _),reading_eq s _ (by omega : 0 < m),window_eq,window_eq]
  change mass _ (m+1) - mass _ ((m+1)/(i+1)) = mass _ m - mass _ (m/(i+1)) + _
  rw [Nat.succ_div_of_not_dvd nd,show mass (-2*s.re) (m+1)=mass (-2*s.re) m+power (-2*s.re) m
    from Finset.sum_range_succ _ _]
  ring

private theorem last_energy (s : ℂ) (m : ℕ) :
    reading s (state m) (m+1) = mass (-2*s.re) (m+1)-1 := by
  rw [reading_eq s _ (Nat.succ_pos m),window_eq]
  change _ - mass _ ((m+1)/(m+1)) = _
  rw [Nat.div_self (Nat.succ_pos m)]
  simp [mass,power]

private def stepWeight (s z : ℂ) (m : ℕ) := Complex.exp (-z*(power (-2*s.re) m : ℂ))

/-- Exact signed trace jump at a prime. The new excited state carries the parity of
its index, and its omitted energy window extends all the way back to vacuum. -/
theorem prime_step (s z : ℂ) {m : ℕ} (hm : 0 < m) (hp : (m+1).Prime) :
    signedPartition s z (m+1) = 1 + stepWeight s z m * (signedPartition s z m-1) +
      (-1:ℂ)^m * Complex.exp (-z*((mass (-2*s.re) (m+1)-1:ℝ):ℂ)) := by
  let f (N i : ℕ) := (-1:ℂ)^i * coefficient s z N i
  have older (i : ℕ) (hi : i∈range m) (ne : i≠0) :
      f (m+1) i = stepWeight s z m * f m i := by
    have him := mem_range.mp hi
    simp only [f,coefficient,if_pos him,if_pos (Nat.lt_succ_of_lt him),old_energy s hp (by omega) him,
      Complex.ofReal_add,mul_add,Complex.exp_add,stepWeight]
    ring
  have initialSum : (∑ i ∈ range m, f (m+1) i) - stepWeight s z m * (∑ i ∈ range m, f m i) =
      1-stepWeight s z m := by
    rw [mul_sum,←sum_sub_distrib,sum_eq_single (0:ℕ)]
    · simp only [f,pow_zero,vacuum_coefficient s z hm,vacuum_coefficient s z (Nat.succ_pos m),mul_one]
    · intro i hi ne
      rw [older i hi ne,sub_self]
    · exact fun hn => (hn (mem_range.mpr hm)).elim
  change (∑ i ∈ range (m+1), f (m+1) i) = 1 + stepWeight s z m*((∑ i ∈ range m,f m i)-1) + _
  rw [Finset.sum_range_succ]
  have last : f (m+1) m = (-1:ℂ)^m * Complex.exp (-z*((mass (-2*s.re) (m+1)-1:ℝ):ℂ)) := by
    simp only [f,coefficient,if_pos (Nat.lt_succ_self m),last_energy]
  rw [last]
  linear_combination initialSum

/-- Beyond the critical line the new state at every sufficiently large prime contributes
a nonvanishing jump, including for complex inverse temperatures. -/
theorem no_signed_limit_right {s : ℂ} (hs : 1/2 < s.re) (z L : ℂ) :
    ¬ Tendsto (signedPartition s z) atTop (𝓝 L) := by
  intro conv
  have large (n : ℕ) : ∃ m : ℕ, n ≤ m ∧ 0 < m ∧ (m+1).Prime := by
    obtain ⟨p,hn,hp⟩ := Nat.exists_infinite_primes (n+2)
    refine ⟨p-1,by omega,by omega,?_⟩
    rwa [Nat.sub_add_cancel (by omega : 1≤p)]
  choose q hq pos prime using large
  have inf : Tendsto q atTop atTop := tendsto_atTop_mono (f:=id) hq tendsto_id
  have next : Tendsto (fun n => q n+1) atTop atTop :=
    tendsto_atTop_mono (f:=q) (fun n => Nat.le_succ _) inf
  let t := -2*s.re
  have summable := (summable_power_iff t).mpr (by dsimp [t]; linarith only [hs])
  have wt : Tendsto (stepWeight s z ∘ q) atTop (𝓝 1) := by
    have zero := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (summable.tendsto_atTop_zero.comp inf)).const_mul (-z)
    simpa only [stepWeight,Function.comp_def,t,Complex.ofReal_zero,mul_zero,Complex.exp_zero] using
      Complex.continuous_exp.continuousAt.tendsto.comp zero
  have old := (conv.comp inf).sub_const 1
  have jump := (conv.comp next).sub ((wt.mul old).const_add 1)
  simp only [one_mul,show (1:ℂ)+(L-1)=L by ring,sub_self] at jump
  have vanish : Tendsto (fun n => ‖Complex.exp (-z*((mass t (q n+1)-1:ℝ):ℂ))‖) atTop (𝓝 0) := by
    have h := jump.norm
    rw [norm_zero] at h
    apply h.congr
    intro n
    change ‖signedPartition s z (q n+1) - (1+stepWeight s z (q n)*(signedPartition s z (q n)-1))‖ = _
    rw [prime_step s z (pos n) (prime n),add_sub_cancel_left,norm_mul,norm_pow,norm_neg,norm_one,
      one_pow,one_mul]
  have M : Tendsto (mass t) atTop (𝓝 (∑' i,power t i)) := summable.hasSum.tendsto_sum_nat
  have arg := (Complex.continuous_ofReal.continuousAt.tendsto.comp ((M.comp next).sub_const 1)).const_mul (-z)
  have physical := (Complex.continuous_exp.continuousAt.tendsto.comp arg).norm
  exact (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)) (tendsto_nhds_unique physical vanish)

#print axioms prime_step
#print axioms no_signed_limit_right
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval
