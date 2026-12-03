import GaloisForLFunctions.RHTower.Sieve.CoprimeE3BlockReplacement
import GaloisForLFunctions.RHTower.NicolasPrimorialInequalityRH

/-! # A common prime subdivision for finitely many clocks -/

open Filter Finset Real
namespace GaloisForLFunctions.HTGeometry.AdaptiveSampling.CenteredOccupation.PrimeSubdivisions
noncomputable section

/-- Every sufficiently large interval (n, 8n] contains a prime dividing
none of a family of windings whose total logarithmic size is at most n. -/
theorem common_prime :
    ∀ᶠ n : ℕ in atTop, ∀ (P : ℕ) (Q : ℕ→ℕ), (∀ s≤P, 0<Q s) →
      (∑ s ∈ range (P+1), log (Q s) : ℝ)≤n →
      ∃ p : ℕ, p.Prime ∧ n<p ∧ p≤8*n ∧ ∀ s≤P, ¬p∣Q s := by
  have ht : ∀ᶠ n : ℕ in atTop, 2/5*(8*(n:ℝ))≤Chebyshev.theta (8*(n:ℝ)) :=
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<8)).eventually
      RHTower.eventually_two_fifths_le_theta
  filter_upwards [ht, eventually_ge_atTop (1:ℕ)] with n hn hn1
  intro P Q hQ hsum
  let M := ∏ s ∈ range (P+1), Q s
  have hm : 0<M := prod_pos fun s hs => hQ s (Nat.le_of_lt_succ (mem_range.mp hs))
  have hlog : log (M:ℝ)≤n := by
    dsimp only [M]
    rw [Nat.cast_prod,Real.log_prod]
    · exact hsum
    · intro s hs
      exact Nat.cast_ne_zero.mpr (hQ s (Nat.le_of_lt_succ (mem_range.mp hs))).ne'
  have hprod := primorial_pos n
  have htheta := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n : (0:ℝ)≤n)
  have h4 : log 4 < 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    change (2:ℝ)*log 2<2
    linarith only [Real.log_two_lt_d9]
  have hbound : log ((primorial n*M:ℕ):ℝ)<Chebyshev.theta (8*(n:ℝ)) := by
    rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr hprod.ne') (Nat.cast_ne_zero.mpr hm.ne'),
      RHTower.log_primorial_eq_theta]
    linarith only [hlog,htheta,mul_lt_mul_of_pos_right h4 (show 0<(n:ℝ) by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)),
      hn]
  obtain ⟨p,hp,hpn,hd⟩ := RHTower.Sieve.exists_prime_le_not_dvd (Nat.mul_ne_zero hprod.ne' hm.ne') hbound
  refine ⟨p,hp,lt_of_not_ge (fun h => hd (dvd_mul_of_dvd_left (hp.dvd_primorial_iff.mpr h) _)),by exact_mod_cast hpn,?_⟩
  intro s hs h
  exact hd (dvd_mul_of_dvd_right (h.trans (dvd_prod_of_mem Q (mem_range.mpr (Nat.lt_succ_of_le hs)))) _)

#print axioms common_prime
end
end GaloisForLFunctions.HTGeometry.AdaptiveSampling.CenteredOccupation.PrimeSubdivisions
