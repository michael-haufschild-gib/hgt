import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ThermalAssembly.Weights
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.BoundedDuality.Ray
import GaloisForLFunctions.RHTower.Sieve.DivisorBound
import GaloisForLFunctions.RHTower.Sieve.VaughanTypeIICoefficients

/-! # The number of emission branches costs only a subpower of the occupation label -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ThermalAssembly

open Finset ModeCapacities BoundedDuality NormalizedTime ParticleAssembly NormalizedTrace
open _root_.RHTower.Sieve (card_divisorsAntidiagonal card_divisors_le_rpow divisorBoundConst divisorBoundConst_pos)

/-- At least one ordinary branch receives the reciprocal of the divisor count.
Its powered weight bounds the cost of normalizing the entire input. -/
theorem divisor_majorant (s : ℂ) (ha : 0≤2*s.re) (t : Duration) (n : ℕ+) :
    ParticleAssembly.survival s t n ≤ (n.val.divisors.card:ℝ)^(2*s.re) * boltzmann (t.val*(2*s.re)) n := by
  let u := emit t.val
  let v := survive t.val
  let a := 2*s.re
  have hu : positive u := emit_pos t.property
  have hv : positive v := survive_pos t.val
  let b := atom u v n
  let D := (n.val.divisors.card:ℝ)
  let vacuum : n.val.divisorsAntidiagonal := ⟨(1,n.val),Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,n.ne_zero⟩⟩
  obtain ⟨i,_,largest⟩ := exists_max_image (univ : Finset n.val.divisorsAntidiagonal) b ⟨vacuum,mem_univ _⟩
  have average : 1 ≤ D*b i := calc
    1 = ∑ j, b j := (atom_sum hu hv n).symm
    _ ≤ ∑ _j : n.val.divisorsAntidiagonal, b i := sum_le_sum fun j hj => largest j hj
    _ = D*b i := by simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,card_divisorsAntidiagonal,D]
  let M := LossChannel.mass (raw s t.val) n
  have massBound : (b i)^a ≤ M := by
    change _ ≤ LossChannel.mass (kernel s u v) n
    rw [column_moment s hu hv]
    exact single_le_sum (fun j _ => (Real.rpow_pos_of_pos (atom_pos hu hv n j) a).le) (mem_univ i)
  have scale : 1 ≤ D^a*M := calc
    1 = (1:ℝ)^a := (Real.one_rpow _).symm
    _ ≤ (D*b i)^a := Real.rpow_le_rpow zero_le_one average ha
    _ = D^a*(b i)^a := Real.mul_rpow (Nat.cast_nonneg _) (atom_pos hu hv n i).le
    _ ≤ _ := mul_le_mul_of_nonneg_left massBound (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have numerator : ‖raw s t.val 1 n‖^2 = boltzmann (t.val*a) n :=
    (kernel_norm s hu hv 1 n).trans ((congrArg (fun y : ℝ => y^a) (vacuum_probability t.val n)).trans
      (boltzmann_power t.val a n))
  have measured : ParticleAssembly.survival s t n=boltzmann (t.val*a) n/M := by
    rw [ParticleAssembly.survival,calibrated,gained_probability (calibrated_isometric s t),one_mul,numerator]
  rw [measured]
  apply (div_le_iff₀ (mass_pos s u v n)).mpr
  calc
    _ = boltzmann (t.val*a) n * 1 := (mul_one _).symm
    _ ≤ boltzmann (t.val*a) n * (D^a*M) := mul_le_mul_of_nonneg_left scale (boltzmann_pos _ n).le
    _ = _ := by change _ = D^a * boltzmann (t.val*a) n * M; ring

/-- Any margin in the inverse-temperature exponent absorbs the divisor count uniformly
over all occupations, including inputs consisting of one repeatedly occupied prime. -/
theorem subpower_majorant {β : ℝ} (s : ℂ) (ha : 0<2*s.re) (t : Duration) (inside : 1<β+t.val*(2*s.re)) :
    ∃ r C : ℝ, 1<r ∧ 0<C ∧ ∀ n, oneSample β s t n ≤ C*boltzmann r n := by
  let a := 2*s.re
  let ε := (β+t.val*a-1)/(2*a)
  have positive : 0<a := ha
  have surplus : 1<β+t.val*a := inside
  have pos : 0<ε := div_pos (sub_pos.mpr surplus) (mul_pos (by norm_num) positive)
  have margin : ε*a=(β+t.val*a-1)/2 := by
    dsimp only [ε]
    field_simp [positive.ne']
  let r := β+t.val*a-ε*a
  have hr : 1<r := by dsimp only [r]; rw [margin]; linarith only [surplus]
  let C := divisorBoundConst ε
  have hC : 0<C := divisorBoundConst_pos pos
  refine ⟨r,C^a,hr,Real.rpow_pos_of_pos hC a,?_⟩
  intro n
  have natPower : (n.val:ℝ)^ε=boltzmann (-ε) n := by
    rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr n.pos),boltzmann,neg_neg,energy,mul_comm]
  have divisorBound : (n.val.divisors.card:ℝ) ≤ C*(n.val:ℝ)^ε := card_divisors_le_rpow pos n.ne_zero
  rw [natPower] at divisorBound
  have divPow : (n.val.divisors.card:ℝ)^a ≤ C^a*boltzmann (-ε*a) n := by
    have up := Real.rpow_le_rpow (Nat.cast_nonneg _) divisorBound ha.le
    rwa [Real.mul_rpow hC.le (boltzmann_pos _ _).le,boltzmann_power] at up
  have small := (divisor_majorant s ha.le t n).trans (mul_le_mul_of_nonneg_right divPow (boltzmann_pos _ _).le)
  have weighted := mul_le_mul_of_nonneg_left small (boltzmann_pos β n).le
  refine weighted.trans_eq ?_
  change boltzmann β n * (C^a*boltzmann (-ε*a) n*boltzmann (t.val*a) n)=C^a*boltzmann r n
  have expr : r=β+(-ε*a+t.val*a) := by dsimp only [r]; ring
  rw [expr,boltzmann_add β (-ε*a+t.val*a),boltzmann_add (-ε*a) (t.val*a)]
  ring

#print axioms divisor_majorant
#print axioms subpower_majorant

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ThermalAssembly
