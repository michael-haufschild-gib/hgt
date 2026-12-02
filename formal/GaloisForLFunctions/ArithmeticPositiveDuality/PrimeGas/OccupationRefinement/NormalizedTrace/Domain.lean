import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace.Bounds
import GaloisForLFunctions.RHTower.DyadicEulerTelescope

/-! # Exact convergence domain of the thermal no-emission measurement -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace

open NormalizedTime

def contribution (β a : ℝ) (t : TraceTime) (n : ℕ+) := boltzmann β n * population a t n

theorem contribution_pos (β a : ℝ) (t : TraceTime) (n : ℕ+) : 0 < contribution β a t n :=
  mul_pos (boltzmann_pos _ n) (population_pos _ t n)

private theorem finite {β a : ℝ} (hβ : 0≤β) (t : TraceTime) (inside : 1<β+t.val*max a 0) :
    Summable (contribution β a t) := by
  have compare (r : ℝ) (good : 1<β+r) (upper : ∀ n, population a t n ≤ boltzmann r n) :
      Summable (contribution β a t) := by
    apply Summable.of_nonneg_of_le (fun n => (contribution_pos _ _ _ n).le) _ ((summable_boltzmann_iff _).mpr good)
    intro n
    rw [contribution,boltzmann_add]
    exact mul_le_mul_of_nonneg_left (upper n) (boltzmann_pos _ n).le
  by_cases negA : a ≤ 0
  · rw [max_eq_right negA,mul_zero,add_zero] at inside
    apply compare 0 (by simpa only [add_zero] using inside)
    intro n
    simpa only [boltzmann,neg_zero,zero_mul,Real.exp_zero] using population_le_one a t n
  rw [max_eq_left (le_of_not_ge negA)] at inside
  by_cases small : a ≤ 1
  · exact compare _ inside (population_le_power small t)
  apply compare t.val (lt_of_lt_of_le t.property (le_add_of_nonneg_left hβ))
  intro n
  exact (population_antitone t n (le_of_not_ge small)).trans_eq (population_one t n)

private theorem infinite {β a : ℝ} (t : TraceTime) (outside : β+t.val*max a 0 ≤ 1) :
    ¬Summable (contribution β a t) := by
  intro all
  have injective : Function.Injective singlePrime := fun _ _ h => Subtype.ext (congrArg PNat.val h)
  have primes := all.comp_injective injective
  apply _root_.RHTower.not_summable_primeReciprocal
  apply Summable.of_nonneg_of_le (fun p : Nat.Primes => (one_div_pos.mpr (Nat.cast_pos.mpr p.property.pos)).le) _
    (primes.mul_left (2:ℝ))
  intro p
  have basic := prime_lower a t p
  have compare : boltzmann 1 (singlePrime p) ≤ boltzmann (β+t.val*max a 0) (singlePrime p) :=
    boltzmann_antitone (singlePrime p) outside
  rw [boltzmann_at_one,boltzmann_add] at compare
  have weighed := mul_le_mul_of_nonneg_left basic (boltzmann_pos β (singlePrime p)).le
  change 1/(p.val:ℝ) ≤ 2*(boltzmann β (singlePrime p)*population a t (singlePrime p))
  exact compare.trans (by linarith only [weighed])

/-- The exact domain includes the unprepared gas at inverse temperature zero.
Divergence outside the domain is already visible on one-particle inputs. -/
theorem summable_iff {β : ℝ} (hβ : 0≤β) (a : ℝ) (t : TraceTime) :
    Summable (contribution β a t) ↔ 1 < β+t.val*max a 0 :=
  ⟨fun h => lt_of_not_ge (fun outside => infinite t outside h), finite hβ t⟩

#print axioms summable_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace
