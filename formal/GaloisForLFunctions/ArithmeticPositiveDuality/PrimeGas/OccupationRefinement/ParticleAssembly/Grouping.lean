import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ParticleAssembly.Rows
import Mathlib.Data.Nat.Choose.Vandermonde

/-! # Merging two groups forgets the origin of each emitted prime -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ParticleAssembly

open Finset

def counts (m n : ℕ) := range (m+1) ×ˢ range (n+1)
def emitted (x : ℝ) (m i : ℕ) := (m.choose i:ℝ)*x^i
def separate (x : ℝ) (m n : ℕ) (d : ℕ × ℕ) := emitted x m d.1 * emitted x n d.2
def merged (x : ℝ) (m n : ℕ) (d : ℕ × ℕ) := emitted x (m+n) (d.1+d.2)

private def fiber (m n k : ℕ) := (counts m n).filter fun d => d.1+d.2=k

private theorem in_counts {m n : ℕ} {d : ℕ × ℕ} :
    d ∈ counts m n ↔ d.1 ≤ m ∧ d.2≤n := by simp only [counts,mem_product,mem_range_succ_iff]

theorem emitted_pos {x : ℝ} (hx : 0<x) {m i : ℕ} (hi : i ≤ m) : 0 < emitted x m i :=
  mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hi)) (pow_pos hx _)

theorem separate_pos {x : ℝ} (hx : 0<x) {m n : ℕ} {d : ℕ × ℕ} (h : d∈counts m n) :
    0<separate x m n d := mul_pos (emitted_pos hx (in_counts.mp h).1) (emitted_pos hx (in_counts.mp h).2)

/-- Vandermonde's identity restricted to possible emission counts, so all terms are positive. -/
private theorem fiber_weight (x : ℝ) (m n k : ℕ) :
    ∑ d ∈ fiber m n k, separate x m n d = emitted x (m+n) k := by
  let f (d : ℕ × ℕ) := m.choose d.1 * n.choose d.2
  have counted : ∑ d ∈ fiber m n k, f d = (m+n).choose k := by
    rw [Nat.add_choose_eq]
    apply sum_subset
    · intro d hd
      exact HasAntidiagonal.mem_antidiagonal.mpr (mem_filter.mp hd).2
    · intro d hd outside
      have bad : ¬(d.1 ≤ m ∧ d.2≤n) := fun h =>
        outside (mem_filter.mpr ⟨in_counts.mpr h,HasAntidiagonal.mem_antidiagonal.mp hd⟩)
      by_cases le : d.1 ≤ m
      · have right : n<d.2 := lt_of_not_ge (fun h => bad ⟨le,h⟩)
        exact mul_eq_zero_of_right _ (Nat.choose_eq_zero_of_lt right)
      · exact mul_eq_zero_of_left (Nat.choose_eq_zero_of_lt (lt_of_not_ge le)) _
  calc
    _ = ∑ d ∈ fiber m n k, (f d:ℝ)*x^k := by
      apply sum_congr rfl
      intro d hd
      have total := (mem_filter.mp hd).2
      change d.1+d.2=k at total
      dsimp only [f]
      rw [←total,pow_add,separate,emitted,emitted,Nat.cast_mul]
      ring
    _ = _ := by rw [←sum_mul,←Nat.cast_sum,counted,emitted]

theorem separate_le {x : ℝ} (hx : 0<x) {m n : ℕ} {d : ℕ × ℕ} (h : d∈counts m n) :
    separate x m n d ≤ merged x m n d := by
  rw [merged,←fiber_weight]
  exact single_le_sum (fun j hj => (separate_pos hx (mem_filter.mp hj).1).le)
    (mem_filter.mpr ⟨h,rfl⟩)

/-- With particles in both inputs, a single emitted particle has two possible origins. -/
theorem collision {x : ℝ} (hx : 0<x) {m n : ℕ} (hm : 0 < m) (hn : 0<n) :
    ∃ d ∈ counts m n, separate x m n d < merged x m n d := by
  refine ⟨(1,0),in_counts.mpr ⟨hm,Nat.zero_le _⟩,?_⟩
  change emitted x m 1 * emitted x n 0 < emitted x (m+n) 1
  simp only [emitted,Nat.choose_one_right,Nat.choose_zero_right,Nat.cast_one,pow_zero,pow_one,mul_one,Nat.cast_add]
  exact mul_lt_mul_of_pos_right (lt_add_of_pos_right _ (Nat.cast_pos.mpr hn)) hx

private theorem weighted_power (a : ℝ) {y : ℝ} (hy : 0<y) : y^a = y*y^(a-1) := by
  calc
    _ = y^(1+(a-1)) := congrArg (fun r : ℝ => y^r) (by ring)
    _ = _ := by rw [Real.rpow_add hy,Real.rpow_one]

theorem separate_sum (a : ℝ) {x : ℝ} (hx : 0<x) (m n : ℕ) :
    row a x m * row a x n =
      ∑ d ∈ counts m n, separate x m n d * (separate x m n d)^(a-1) := by
  change (∑ i ∈ range (m+1), (emitted x m i)^a) * (∑ j ∈ range (n+1), (emitted x n j)^a) = _
  rw [sum_mul_sum,counts,sum_product]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [←Real.mul_rpow (emitted_pos hx (mem_range_succ_iff.mp hi)).le (emitted_pos hx (mem_range_succ_iff.mp hj)).le]
  exact weighted_power a (separate_pos hx (in_counts.mpr ⟨mem_range_succ_iff.mp hi,mem_range_succ_iff.mp hj⟩) :
    0 < separate x m n (i,j))

theorem merged_sum (a : ℝ) {x : ℝ} (hx : 0<x) (m n : ℕ) :
    row a x (m+n) = ∑ d ∈ counts m n, separate x m n d * (merged x m n d)^(a-1) := by
  let total (d : ℕ × ℕ) := d.1+d.2
  have maps (d) (hd : d∈counts m n) : total d ∈ range (m+n+1) :=
    mem_range_succ_iff.mpr (Nat.add_le_add (in_counts.mp hd).1 (in_counts.mp hd).2)
  rw [←sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro k hk
  change (emitted x (m+n) k)^a =
    ∑ d ∈ fiber m n k, separate x m n d * (merged x m n d)^(a-1)
  rw [weighted_power a (emitted_pos hx (mem_range_succ_iff.mp hk))]
  calc
    _ = ∑ d ∈ fiber m n k, separate x m n d * (emitted x (m+n) k)^(a-1) := by
      rw [←sum_mul,fiber_weight]
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      rw [merged,show d.1+d.2=k from (mem_filter.mp hd).2]

#print axioms collision
#print axioms merged_sum

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ParticleAssembly
