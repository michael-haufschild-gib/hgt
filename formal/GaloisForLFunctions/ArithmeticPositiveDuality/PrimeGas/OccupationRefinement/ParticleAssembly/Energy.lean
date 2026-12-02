import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ParticleAssembly.Products
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTime.Instrument

/-! # Energy read from complete survival and its behavior under assembly -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ParticleAssembly

open Finset ModeCapacities NormalizedTime

theorem stay_pos (s : ℂ) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (n : ℕ+) :
    0 < stay s u v n := (stay_reciprocal s hu hv n).symm ▸ one_div_pos.mpr (inverse_pos _ hu hv n)

theorem stay_le_one (s : ℂ) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (n : ℕ+) :
    stay s u v n ≤ 1 := by
  have one (a x : ℝ) (hx : 0<x) (k : ℕ) : 1 ≤ row a x k := by
    have term := single_le_sum (f:=fun j => ((k.choose j:ℝ)*x^j)^a)
      (fun j hj => (Real.rpow_pos_of_pos (emitted_pos hx (mem_range_succ_iff.mp hj)) a).le)
      (show 0 ∈ range (k+1) from mem_range_succ_iff.mpr (Nat.zero_le _))
    simpa only [Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one,Real.one_rpow,row] using term
  rw [stay_reciprocal s hu hv]
  apply (div_le_iff₀ (inverse_pos _ hu hv n)).mpr
  rw [one_mul,inverse_product _ _ _ n n.val.primeFactors Subset.rfl]
  apply one_le_prod
  intro p hp
  let q : Nat.Primes := ⟨p,Nat.prime_of_mem_primeFactors hp⟩
  exact one _ _ (div_pos (hu q) (hv q)) _

/-- Reading the normalized vacuum branch of the physical apparatus on state n. -/
def survival (s : ℂ) (t : Duration) (n : ℕ+) := ‖calibrated s t 1 n‖^2

theorem survival_pos (s : ℂ) (t : Duration) (n : ℕ+) : 0 < survival s t n :=
  stay_pos s (emit_pos t.property) (survive_pos t.val) n

theorem survival_le_one (s : ℂ) (t : Duration) (n : ℕ+) : survival s t n ≤ 1 :=
  stay_le_one s (emit_pos t.property) (survive_pos t.val) n

theorem survival_unit (s : ℂ) (t : Duration) : survival s t 1 = 1 := by
  change stay s (emit t.val) (survive t.val) 1 = 1
  rw [stay_reciprocal s (emit_pos t.property) (survive_pos t.val),show (1:ℕ+).val=1 from rfl,
    inverseStay,_root_.RHTower.Sieve.localEuler_one,div_one]

theorem survival_on_line (s : ℂ) (h : s.re=1/2) (t : Duration) (n : ℕ+) :
    survival s t n = Real.exp (-t.val*energy n) := by
  rw [survival,calibrated,raw,gain_on_line s (emit_pos t.property) (survive_pos t.val) h,
    kernel_norm s (emit_pos t.property) (survive_pos t.val),h,show (2:ℝ)*(1/2)=1 by norm_num,Real.rpow_one]
  exact vacuum_probability t.val n

/-- Energy inferred from the observed survival probability over a fixed positive duration. -/
def observedEnergy (s : ℂ) (t : Duration) (n : ℕ+) := -Real.log (survival s t n)/t.val

theorem energy_on_line (s : ℂ) (h : s.re=1/2) (t : Duration) (n : ℕ+) : observedEnergy s t n=energy n := by
  have ht : 0<t.val := t.property
  rw [observedEnergy,survival_on_line s h,Real.log_exp,neg_mul,neg_neg,mul_div_cancel_left₀ _ ht.ne']

/-- The energies inferred from the actual apparatus add exactly on coprime pairs or on the critical line. -/
theorem energy_add_iff (s : ℂ) (t : Duration) (m n : ℕ+) :
    observedEnergy s t (m*n)=observedEnergy s t m+observedEnergy s t n ↔ s.re=1/2 ∨ m.val.Coprime n.val := by
  have lhs : observedEnergy s t m+observedEnergy s t n = -Real.log (survival s t m*survival s t n)/t.val := by
    rw [Real.log_mul (survival_pos s t m).ne' (survival_pos s t n).ne',neg_add,add_div]
    rfl
  have ht : 0<t.val := t.property
  rw [lhs,observedEnergy,div_left_inj' ht.ne',neg_inj]
  have inj : Real.log (survival s t (m*n))=Real.log (survival s t m*survival s t n) ↔
      survival s t (m*n)=survival s t m*survival s t n :=
    ⟨fun h => by
      simpa only [Real.exp_log (survival_pos s t _),Real.exp_log (mul_pos (survival_pos s t m) (survival_pos s t n))]
        using congrArg Real.exp h,congrArg Real.log⟩
  rw [inj]
  exact (assembly s (emit_pos t.property) (survive_pos t.val) m n).1

private theorem two_share : ¬(2:ℕ).Coprime 2 :=
  Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,dvd_refl _,dvd_refl _⟩

/-- Combining two copies of prime 2 suffices to test energy additivity for the entire gas. -/
theorem critical_iff_additive (s : ℂ) (t : Duration) :
    ((∀ m n, observedEnergy s t (m*n)=observedEnergy s t m+observedEnergy s t n) ↔ s.re=1/2) ∧
    ((observedEnergy s t (2*2)=observedEnergy s t 2+observedEnergy s t 2) ↔ s.re=1/2) := by
  have test : (observedEnergy s t (2*2)=observedEnergy s t 2+observedEnergy s t 2) ↔ s.re=1/2 := by
    rw [energy_add_iff]
    exact or_iff_left two_share
  exact ⟨⟨fun h => test.mp (h 2 2),fun line m n => (energy_add_iff s t m n).mpr (Or.inl line)⟩,test⟩

#print axioms energy_on_line
#print axioms energy_add_iff
#print axioms critical_iff_additive

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ParticleAssembly
