import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.BoundedDuality.Ray
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTime.Columns

/-! # Dispersion of one species detects growth and decay of unnormalized columns -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.BoundedDuality

open Filter Finset ModeCapacities CoherentRay SquareTest LossChannel
open scoped Topology

private theorem envelope_zero {x : ℝ} (hx : 0<x) (small : x<1) :
    Tendsto (envelope x) atTop (𝓝 0) := by
  have var : Tendsto (fun n : ℕ => (n:ℝ)*x*(1-x)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hx).atTop_mul_const (sub_pos.mpr small)
  have collision := _root_.RHTower.IntegerCubeAperture.tendsto_binomial_rowSquare_zero
    (fun n => n) (fun _ => x) (fun _ => ⟨hx.le,small.le⟩) var
  change Tendsto (fun n : ℕ => Real.sqrt (HTGeometry.bernsteinRowSquare x (1-x) n)) atTop (𝓝 0)
  simpa only [Function.comp_def,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp collision

private theorem envelope_power {u v : ℕ → ℝ} (hu : positive u) (hv : positive v)
    (p : Nat.Primes) {b : ℝ} (hb : 0<b) :
    Tendsto (fun n => (envelope (share u v p) n)^b) atTop (𝓝 0) := by
  have small : share u v p<1 := by linarith only [share_sum hu hv p,share_pos hv hu p]
  simpa only [Real.zero_rpow hb.ne'] using
    (envelope_zero (share_pos hu hv p) small).rpow_const (Or.inr hb.le)

/-- Above the line binomial dispersion sends the entire squared column norm to zero. -/
theorem decay (s : ℂ) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (p : Nat.Primes)
    (right : 1/2<s.re) : Tendsto (fun n => mass (kernel s u v) (rayState p n)) atTop (𝓝 0) := by
  let a := 2*s.re
  have pos : 0<a-1 := by dsimp [a]; linarith only [right]
  apply tendsto_order.mpr
  constructor
  · intro l hl
    exact Filter.Eventually.of_forall fun n => hl.trans (NormalizedTime.mass_pos s u v _)
  · intro h hh
    filter_upwards [(envelope_power hu hv p pos).eventually_lt_const hh] with n hn
    apply lt_of_le_of_lt _ hn
    let N := rayState p n
    let E := envelope (share u v p) n
    have term (i : N.val.divisorsAntidiagonal) : (atom u v N i)^a ≤ atom u v N i*E^(a-1) := by
      let b := atom u v N i
      have hb := atom_pos hu hv N i
      have le : b≤E := atom_le_envelope hu hv p n i
      calc
        _ = b^(1:ℝ)*b^(a-1) := by rw [←Real.rpow_add hb,show 1+(a-1)=a by abel]
        _ ≤ _ := by rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.le le pos.le) hb.le
    rw [column_moment s hu hv]
    calc
      _ ≤ ∑ i, atom u v N i*E^(a-1) := sum_le_sum fun i _ => term i
      _ = _ := by rw [←sum_mul,atom_sum hu hv,one_mul]

/-- Below the line, retaining any fixed species and allowing arbitrarily many copies
already gives unbounded column norms. -/
theorem growth (s : ℂ) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (p : Nat.Primes)
    (left : s.re<1/2) : Tendsto (fun n => mass (kernel s u v) (rayState p n)) atTop atTop := by
  let a := 2*s.re
  have pos : 0<1-a := by dsimp [a]; linarith only [left]
  apply tendsto_atTop.mpr
  intro r
  let C := max r 1
  have positive : 0<C := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [(envelope_power hu hv p pos).eventually_lt_const (one_div_pos.mpr positive)] with n hn
  let N := rayState p n
  let E := envelope (share u v p) n
  have term (i : N.val.divisorsAntidiagonal) : atom u v N i ≤ (atom u v N i)^a * E^(1-a) := by
    let b := atom u v N i
    have hb := atom_pos hu hv N i
    calc
      _ = b^a*b^(1-a) := by rw [←Real.rpow_add hb,add_sub_cancel,Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.le (atom_le_envelope hu hv p n i) pos.le)
        (Real.rpow_pos_of_pos hb a).le
  have lower : 1 ≤ mass (kernel s u v) N * E^(1-a) := by
    calc
      1 = ∑ i, atom u v N i := (atom_sum hu hv N).symm
      _ ≤ ∑ i, (atom u v N i)^a*E^(1-a) := sum_le_sum fun i _ => term i
      _ = _ := by rw [←sum_mul,column_moment s hu hv]
  have tight : C*E^(1-a)<1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ positive).mp hn
  apply (le_max_left r 1).trans
  by_contra! below
  exact (not_lt_of_ge lower) ((mul_le_mul_of_nonneg_right below.le
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _)).trans_lt tight)

#print axioms decay
#print axioms growth

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.BoundedDuality
