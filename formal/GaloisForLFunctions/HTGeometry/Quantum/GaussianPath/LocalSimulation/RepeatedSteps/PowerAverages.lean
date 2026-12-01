import GaloisForLFunctions.HTGeometry.UnitPowerSumOscillation
import Mathlib.Tactic

/-! # Spectral mass forced by a uniformly tracked sequence of powers -/

open Finset Complex
namespace GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps
noncomputable section
variable {I : Type*} [Fintype I]

private theorem sum_floor (z : I → ℂ) (b : I → ℝ) (u : ℝ) (N : ℕ)
    (hp : ∀ n<N, u≤∑ i, b i*(z i^n).re) :
    (N:ℝ)*u≤∑ i, b i*(∑ n ∈ range N, z i^n).re := by
  have h := sum_le_sum (s:=range N) (fun n hn => hp n (mem_range.mp hn))
  rw [sum_const,card_range,nsmul_eq_mul,sum_comm] at h
  simpa only [Complex.re_sum,Finset.mul_sum] using h

/-- A positive mean at every tracked step requires a spectral point
within inverse record length of the target frequency. -/
theorem resolution (z : I → ℂ) (hz : ∀ i, ‖z i‖=1) (b : I → ℝ)
    (hb : ∀ i, 0≤b i) (hm : ∑ i, b i=1) {δ : ℝ} (hδ : 0<δ)
    (hsep : ∀ i, δ≤‖z i-1‖) (u : ℝ) (N : ℕ) (hp : ∀ n<N, u≤∑ i, b i*(z i^n).re) :
    (N:ℝ)*u*δ≤2 := by
  have hbound (i : I) : (∑ n ∈ range N, z i^n).re≤2/δ := by
    have hi : z i≠1 := fun h => (lt_irrefl (0:ℝ)) (by
      simpa only [h,sub_self,norm_zero] using hδ.trans_le (hsep i))
    exact (re_le_norm _).trans ((norm_geom_sum_le_of_norm_le_one (hz i).le hi N).trans
      (div_le_div_of_nonneg_left (by norm_num) hδ (hsep i)))
  have h := (sum_floor z b u N hp).trans
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbound i) (hb i))
  rw [←sum_mul,hm,one_mul] at h
  exact (le_div_iff₀ hδ).mp h

/-- Infinite tracking forces an atom of mass at least u at the target
frequency itself. All other geometric sums are bounded independently of N. -/
theorem atom_floor (z : I → ℂ) (hz : ∀ i, ‖z i‖=1) (b : I → ℝ) (hb : ∀ i, 0≤b i)
    (u : ℝ) (hp : ∀ n : ℕ, u≤∑ i, b i*(z i^n).re) :
    u≤∑ i ∈ univ.filter (fun i => z i=1), b i := by
  classical
  let J : Finset I := univ.filter fun i => z i=1
  let K : Finset I := univ.filter fun i => z i≠1
  let t := ∑ i ∈ J, b i
  let A := ∑ i ∈ K, b i*(2/‖z i-1‖)
  change u≤t
  by_contra! h
  obtain ⟨N,hN⟩ := exists_nat_gt (A/(u-t))
  have hsum := sum_floor z b u N (fun n _ => hp n)
  let f (i : I) := b i*(∑ n ∈ range N, z i^n).re
  have he : (∑ i ∈ J, f i)+(∑ i ∈ K, f i)=∑ i, f i := sum_filter_add_sum_filter_not ..
  have hJ : (∑ i ∈ J, f i)=t*(N:ℝ) := by
    rw [show t=∑ i ∈ J, b i by rfl,sum_mul]
    apply sum_congr rfl
    intro i hi
    simp only [f,(mem_filter.mp hi).2,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,Complex.natCast_re]
  have hK : (∑ i ∈ K, f i)≤A := by
    apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left ((re_le_norm _).trans
      (norm_geom_sum_le_of_norm_le_one (hz i).le (mem_filter.mp hi).2 N)) (hb i)
  change (N:ℝ)*u≤∑ i, f i at hsum
  rw [←he,hJ] at hsum
  have ht := (div_lt_iff₀ (sub_pos.mpr h)).mp hN
  linarith only [hsum,hK,ht]

#print axioms resolution
#print axioms atom_floor
end
end GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps
