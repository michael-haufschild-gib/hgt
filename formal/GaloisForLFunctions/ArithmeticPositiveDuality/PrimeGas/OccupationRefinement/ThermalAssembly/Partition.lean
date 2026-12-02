import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ThermalAssembly.Amplitudes
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ThermalAssembly.EnergyShells

/-! # The critical line is where thermal measurement commutes with particle assembly -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ThermalAssembly

open ModeCapacities ParticleAssembly ContinuousLinearMap
open NormalizedTrace (boltzmann summable_boltzmann_iff tsum_boltzmann)

def reading (β : Preparation) (s : ℂ) (t : Duration) (how : Protocol) :=
  (opTrace (effect β s t how)).re

/-- Every occupied pair has the same direction of comparison; the pair of prime twos makes it strict. -/
theorem trace_sides (β : Preparation) (s : ℂ) (t : Duration) (good : 1<β.val+t.val*max (2*s.re) 0) :
    (s.re<1/2 → reading β s t .separate < reading β s t .joined) ∧
      (1/2<s.re → reading β s t .joined < reading β s t .separate) := by
  have series (h : Protocol) := (pair_domain β.val s t h).mpr good
  have read (how : Protocol) : reading β s t how = ∑' d, entry β.val s t how d :=
    congrArg Complex.re (record β s t how ((trace_domain β s t how).mpr good)).2
  rw [read,read]
  let witness : ℕ+ × ℕ+ := (2,2)
  have shared : ¬witness.1.val.Coprime witness.2.val :=
    Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,dvd_refl _,dvd_refl _⟩
  constructor
  · intro lo
    apply Summable.tsum_lt_tsum _ ((entry_comparison β.val s t witness).2.2.mpr ⟨lo,shared⟩) (series .separate) (series .joined)
    intro d
    by_cases h : d.1.val.Coprime d.2.val
    · exact ((entry_comparison β.val s t d).1.mpr (Or.inr h)).ge
    · exact ((entry_comparison β.val s t d).2.2.mpr ⟨lo,h⟩).le
  · intro hi
    apply Summable.tsum_lt_tsum _ ((entry_comparison β.val s t witness).2.1.mpr ⟨hi,shared⟩) (series .joined) (series .separate)
    intro d
    by_cases h : d.1.val.Coprime d.2.val
    · exact ((entry_comparison β.val s t d).1.mpr (Or.inr h)).le
    · exact ((entry_comparison β.val s t d).2.1.mpr ⟨hi,h⟩).le

/-- The independent-sample trace is the square of the one-sample partition. -/
theorem independent_square (β : Preparation) (s : ℂ) (t : Duration) (h : (effect β s t .separate).IsTraceClass) :
    opTrace (effect β s t .separate) = (((∑' n, oneSample β.val s t n : ℝ)^2:ℝ):ℂ) := by
  have good := (trace_domain β s t .separate).mp h
  have one := (single_domain β.val s t).mpr good
  rw [(record β s t .separate h).2]
  exact congrArg Complex.ofReal ((tsum_mul_tsum_of_summable_norm one.norm one.norm).symm.trans (sq _).symm)

/-- At the critical exponent both protocols give the square of the ordinary zeta partition. -/
theorem zeta_square (β : Preparation) (s : ℂ) (line : s.re=1/2) (t : Duration) (finite : 1<β.val+t.val) (how : Protocol) :
    (effect β s t how).IsTraceClass ∧ opTrace (effect β s t how)=(riemannZeta ((β.val+t.val:ℝ):ℂ))^2 := by
  have one : 2*s.re=1 := by rw [line]; norm_num
  have cls : (effect β s t how).IsTraceClass := (trace_domain β s t how).mpr (by
    simpa only [one,max_eq_left zero_le_one,mul_one] using finite)
  refine ⟨cls,?_⟩
  have b := (summable_boltzmann_iff _).mpr finite
  rw [(record β s t how cls).2,tsum_congr (entry_on_line β.val s line t how),←tsum_mul_tsum_of_summable_norm b.norm b.norm,
    Complex.ofReal_mul,tsum_boltzmann finite,sq]

/-- Forgetting which sample supplied each particle preserves the finite two-gas partition exactly
on the critical line and inside the ordinary zeta trace domain. -/
theorem composition_iff (β : Preparation) (s : ℂ) (t : Duration) :
    ((effect β s t .joined).IsTraceClass ∧ (effect β s t .separate).IsTraceClass ∧
      opTrace (effect β s t .joined)=opTrace (effect β s t .separate)) ↔ s.re=1/2 ∧ 1<β.val+t.val := by
  constructor
  · rintro ⟨hj,_,same⟩
    have good := (trace_domain β s t .joined).mp hj
    have read : reading β s t .joined=reading β s t .separate := congrArg Complex.re same
    have line : s.re=1/2 := by
      obtain lo|eqn|hi := lt_trichotomy s.re (1/2)
      · exact False.elim (((trace_sides β s t good).1 lo).ne read.symm)
      · exact eqn
      · exact False.elim (((trace_sides β s t good).2 hi).ne read)
    have one : 2*s.re=1 := by rw [line]; norm_num
    exact ⟨line,by simpa only [one,max_eq_left zero_le_one,mul_one] using good⟩
  · rintro ⟨line,finite⟩
    obtain ⟨hj,j⟩ := zeta_square β s line t finite .joined
    obtain ⟨hs,k⟩ := zeta_square β s line t finite .separate
    exact ⟨hj,hs,j.trans k.symm⟩

def gibbsPreparation (β : TraceTemperature) : Preparation :=
  ⟨β.val,show 0≤β.val from zero_le_one.trans β.property.le⟩

/-- Complete survival for two independently sampled, normalized Gibbs inputs. -/
def gibbsSurvival (β : TraceTemperature) (s : ℂ) (t : Duration) (how : Protocol) :=
  opTrace (effect (gibbsPreparation β) s t how)/(riemannZeta (β.val:ℂ))^2

private theorem gibbs_domain (β : TraceTemperature) (s : ℂ) (t : Duration) :
    1<β.val+t.val*max (2*s.re) 0 :=
  lt_of_lt_of_le β.property (le_add_of_nonneg_right (mul_nonneg (show 0<t.val from t.property).le (le_max_right _ _)))

/-- Each Gibbs reading is a real probability strictly between zero and one.
The input consisting of one prime and one empty sample has a positive chance of emitting. -/
theorem gibbs_probability (β : TraceTemperature) (s : ℂ) (t : Duration) (how : Protocol) :
    ∃ p : Set.Ioo (0:ℝ) 1, gibbsSurvival β s t how=(p.val:ℂ) := by
  let b := boltzmann β.val
  let Z := ∑' n, b n
  let A := ∑' d, entry β.val s t how d
  have one : Summable b := (summable_boltzmann_iff _).mpr β.property
  have pairs := summable_mul_of_summable_norm one.norm one.norm
  have read := (pair_domain β.val s t how).mpr (gibbs_domain β s t)
  have positive : 0<A := by
    have strict := Summable.tsum_lt_tsum (f:=fun _ : ℕ+ × ℕ+ => (0:ℝ))
      (fun d => (entry_pos β.val s t how d).le) (entry_pos β.val s t how (1,1)) summable_zero read
    simpa only [tsum_zero] using strict
  let prime : Nat.Primes := ⟨2,Nat.prime_two⟩
  let n := NormalizedTime.singlePrime prime
  have surviveStrict : survival s t n < 1 := by
    have odds := Real.rpow_pos_of_pos (NormalizedTime.odds_pos prime t) (2*s.re)
    have readPrime : survival s t n=1/(1+(NormalizedTime.odds prime t.val)^(2*s.re)) :=
      NormalizedTime.survival_eq s prime t (NormalizedTime.calibrated_isometric s t)
    rw [readPrime]
    exact (div_lt_one (add_pos zero_lt_one odds)).mpr (lt_add_of_pos_right _ odds)
  have strict : entry β.val s t how (n,1) < b n*b 1 := by
    rw [entry_vacuum,show b 1=1 from boltzmann_unit _,mul_one]
    exact mul_lt_of_lt_one_right (NormalizedTrace.boltzmann_pos _ _) surviveStrict
  have upper : A<Z^2 := calc
    A < ∑' d : ℕ+ × ℕ+, b d.1*b d.2 := Summable.tsum_lt_tsum (entry_le_gibbs β.val s t how) strict read pairs
    _ = Z^2 := (tsum_mul_tsum_of_summable_norm one.norm one.norm).symm.trans (sq Z).symm
  have den := positive.trans upper
  refine ⟨⟨A/Z^2,div_pos positive den,(div_lt_one den).mpr upper⟩,?_⟩
  have cls := (trace_domain (gibbsPreparation β) s t how).mpr (gibbs_domain β s t)
  change opTrace (effect (gibbsPreparation β) s t how)/(riemannZeta (β.val:ℂ))^2=((A/Z^2:ℝ):ℂ)
  rw [(record _ _ _ _ cls).2,Complex.ofReal_div,Complex.ofReal_pow,show (Z:ℂ)=riemannZeta (β.val:ℂ) from tsum_boltzmann β.property]
  rfl

theorem gibbs_agreement_iff (β : TraceTemperature) (s : ℂ) (t : Duration) :
    gibbsSurvival β s t .joined=gibbsSurvival β s t .separate ↔ s.re=1/2 := by
  have ht : 0<t.val := t.property
  have long : 1<β.val+t.val := lt_trans β.property (lt_add_of_pos_right _ ht)
  have cls (how) := (trace_domain (gibbsPreparation β) s t how).mpr (gibbs_domain β s t)
  have nz := riemannZeta_ne_zero_of_one_lt_re (show 1<((β.val:ℂ)).re from β.property)
  rw [gibbsSurvival,gibbsSurvival,div_left_inj' (pow_ne_zero 2 nz)]
  exact ⟨fun h => ((composition_iff (gibbsPreparation β) s t).mp ⟨cls _,cls _,h⟩).1,
    fun h => ((composition_iff (gibbsPreparation β) s t).mpr ⟨h,long⟩).2.2⟩

theorem gibbs_on_line (β : TraceTemperature) (s : ℂ) (h : s.re=1/2) (t : Duration) (how : Protocol) :
    gibbsSurvival β s t how = (riemannZeta ((β.val+t.val:ℝ):ℂ)/riemannZeta (β.val:ℂ))^2 := by
  have finite : 1<β.val+t.val := lt_trans β.property (lt_add_of_pos_right _ (show 0<t.val from t.property))
  rw [gibbsSurvival,(zeta_square (gibbsPreparation β) s h t finite how).2,div_pow]
  rfl

#print axioms trace_sides
#print axioms independent_square
#print axioms zeta_square
#print axioms composition_iff
#print axioms gibbs_probability
#print axioms gibbs_agreement_iff
#print axioms gibbs_on_line

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ThermalAssembly
