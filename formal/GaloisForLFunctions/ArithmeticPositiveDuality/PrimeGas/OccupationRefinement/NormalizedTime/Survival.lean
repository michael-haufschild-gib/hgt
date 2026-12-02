import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTime.Columns
import GaloisForLFunctions.RHTower.WeilProducerZetaQuotientBohrRecurrence

/-! # Prime survival probabilities after arbitrary isometric shell calibration -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTime

open ModeCapacities CoassociativeSplitting LossChannel Finset

def singlePrime (p : Nat.Primes) : ℕ+ := ⟨p.val,p.property.pos⟩
def raw (s : ℂ) (t : ℝ) := kernel s (emit t) (survive t)
def odds (p : Nat.Primes) (t : ℝ) := emit t p.val / survive t p.val

theorem pair_sum (p : Nat.Primes) (F : ℕ × ℕ → ℝ) :
    ∑ d ∈ p.val.divisorsAntidiagonal, F d = F (1,p.val)+F (p.val,1) := by
  have ne : (1,p.val) ≠ (p.val,1) := fun h => p.property.ne_one (congrArg Prod.fst h).symm
  rw [_root_.RHTower.divisorsAntidiagonal_of_prime p.property,sum_insert (by simpa only [mem_singleton] using ne),
    sum_singleton]

/-- The two factorizations of a prime exhaust survival and emission. -/
theorem prime_branches (p : Nat.Primes) (t : Duration) :
    branch (emit t.val) (survive t.val) 1 p.val = survive t.val p.val ∧
    branch (emit t.val) (survive t.val) p.val 1 = emit t.val p.val := by
  let u := emit t.val
  let v := survive t.val
  have left : branch u v 1 p.val = survive t.val p.val :=
    vacuum_probability t.val (singlePrime p)
  have right : branch u v p.val 1 = emit t.val p.val := by
    have h := branch_sum (emit_pos t.property) (survive_pos t.val) (singlePrime p)
    change (∑ d ∈ p.val.divisorsAntidiagonal, branch u v d.1 d.2)=1 at h
    rw [pair_sum p (fun d => branch u v d.1 d.2),left] at h
    change _ = 1 - survive t.val p.val
    linarith only [h]
  exact ⟨left,right⟩

private theorem prime_mass (s : ℂ) (p : Nat.Primes) (t : Duration) :
    mass (raw s t.val) (singlePrime p) =
      (survive t.val p.val)^(2*s.re)+(emit t.val p.val)^(2*s.re) := by
  let F (d : ℕ × ℕ) := (branch (emit t.val) (survive t.val) d.1 d.2)^(2*s.re)
  calc
    _ = ∑ i : p.val.divisorsAntidiagonal, F i.val := by
      unfold mass
      apply sum_congr rfl
      intro i _
      exact kernel_norm s (emit_pos t.property) (survive_pos t.val) _ _
    _ = ∑ d ∈ p.val.divisorsAntidiagonal, F d := by rw [univ_eq_attach,sum_attach _ F]
    _ = _ := by
      rw [pair_sum p F]
      exact congrArg₂ (fun a b : ℝ => a^(2*s.re)+b^(2*s.re)) (prime_branches p t).1 (prime_branches p t).2

def survival (s : ℂ) (g : ℕ+ → ℂ) (p : Nat.Primes) (t : Duration) :=
  ‖gained g (raw s t.val) 1 (singlePrime p)‖^2

theorem odds_pos (p : Nat.Primes) (t : Duration) : 0<odds p t.val :=
  div_pos (emit_pos t.property p) (survive_pos t.val p)

theorem odds_add (p : Nat.Primes) (t r : ℝ) :
    odds p (t+r)=odds p t+odds p r+odds p t*odds p r := by
  have H : survive (t+r) p.val=survive t p.val*survive r p.val := (congrFun (survive_mul t r) p.val).symm
  change (1-survive (t+r) p.val)/survive (t+r) p.val =
    (1-survive t p.val)/survive t p.val+(1-survive r p.val)/survive r p.val+
      ((1-survive t p.val)/survive t p.val)*((1-survive r p.val)/survive r p.val)
  rw [H]
  field_simp [(survive_pos t p).ne',(survive_pos r p).ne']
  ring

/-- The squared survival amplitude is independent of every isometric
column gain, including its phase and its dependence on time and occupation. -/
theorem survival_eq (s : ℂ) {g : ℕ+ → ℂ} (p : Nat.Primes) (t : Duration)
    (iso : isometric (gained g (raw s t.val))) : survival s g p t = 1/(1+(odds p t.val)^(2*s.re)) := by
  rw [survival,gained_probability iso,one_mul,prime_mass]
  change ‖kernel s (emit t.val) (survive t.val) 1 (singlePrime p)‖^2 / _ = _
  have numerator : ‖kernel s (emit t.val) (survive t.val) 1 (singlePrime p)‖^2 =
      (survive t.val p.val)^(2*s.re) :=
    (kernel_norm s (emit_pos t.property) (survive_pos t.val) 1 (singlePrime p)).trans
      (congrArg (fun x : ℝ => x^(2*s.re)) (prime_branches p t).1)
  rw [numerator,odds,Real.div_rpow (emit_pos t.property p).le (survive_pos t.val p).le]
  let a := (survive t.val p.val)^(2*s.re)
  let b := (emit t.val p.val)^(2*s.re)
  have posA : 0<a := Real.rpow_pos_of_pos (survive_pos t.val p) _
  have posB : 0<b := Real.rpow_pos_of_pos (emit_pos t.property p) _
  change a/(a+b)=1/(1+b/a)
  rw [one_add_div posA.ne',one_div,inv_div]

#print axioms odds_add
#print axioms survival_eq

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTime
