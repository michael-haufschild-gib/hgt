import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.FibreSignatures

/-!
# Two-point profiles

A source edge contributes one unit at each end. The total overlap defect is
the gain in multiset intersection after observation. Once one knows which edges
collapse, a factor of one or two converts intersection into a sum of four
individual agreement bits.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction

open _root_.HTGeometry

namespace Edges

variable {X Y Z : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

def hit (a k : X) : ℕ := if k = a then 1 else 0

def count (a b k : X) := hit a k + hit b k

def profile (a b k : X) : ℝ := count a b k

def profiles (G : SimpleGraph X) : Set (X → ℝ) :=
  {u | ∃ a b, G.Adj a b ∧ u = profile a b}

theorem hit_eq {a b : X} {c d : Y} :
    hit a b = hit c d ↔ (b = a ↔ d = c) := by
  by_cases h : b = a <;> by_cases t : d = c <;> simp [hit, h, t]

theorem hit_pos (a b : X) : 0 < hit b a ↔ a = b := by
  by_cases h : a = b <;> simp [hit, h]

theorem count_le (a b k : X) : count a b k ≤ 2 := by
  unfold count hit
  split_ifs <;> decide

theorem count_le_one {a b : X} (h : a ≠ b) (k : X) : count a b k ≤ 1 := by
  by_cases t : k = a
  · simp [count, hit, t, h]
  simp only [count, hit, if_neg t]
  split <;> decide

def factor (a b c d : X) : ℕ := if a = b ∨ c = d then 2 else 1

private theorem doubled (a c d k : X) :
    2 * min (count a a k) (count c d k) = count a a k * count c d k := by
  by_cases t : k = a
  · rw [show count a a k = 2 by simp [count, hit, t], min_eq_right (count_le _ _ _)]
  simp [count, hit, t]

private theorem single_min {x y : ℕ} (h : x ≤ 1) (k : y ≤ 1) : min x y = x * y := by
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
  · simp
  rw [min_eq_right k, one_mul]

/-- On each output the multiplier depends only on whether either edge collapsed. -/
theorem min_to_product (a b c d k : X) :
    factor a b c d * min (count a b k) (count c d k) = count a b k * count c d k := by
  by_cases h : a = b
  · subst b
    exact (show factor a a c d = 2 by simp [factor]) ▸ doubled a c d k
  by_cases g : c = d
  · subst d
    rw [show factor a b c c = 2 by simp [factor], min_comm, mul_comm (count a b k)]
    exact doubled c a b k
  rw [show factor a b c d = 1 by simp [factor, h, g], one_mul]
  exact single_min (count_le_one h _) (count_le_one g _)

variable [Fintype X]

/-- Intersection size with multiplicities retained. -/
def overlap (a b c d : X) : ℕ := ∑ k, min (count a b k) (count c d k)

theorem first_flip (a b c d : X) : overlap a b c d = overlap b a c d := by
  unfold overlap
  apply Finset.sum_congr rfl
  intro k _
  unfold count
  rw [add_comm (hit a k)]

theorem second_flip (a b c d : X) : overlap a b c d = overlap a b d c := by
  unfold overlap
  apply Finset.sum_congr rfl
  intro k _
  unfold count
  rw [add_comm (hit c k)]

theorem flip (a b c d : X) : overlap a b c d = overlap c d a b := by
  unfold overlap
  exact Finset.sum_congr rfl fun _ _ => min_comm _ _

private theorem sum_count (a b : X) (v : X → ℕ) :
    ∑ k, count a b k * v k = v a + v b := by
  simp only [count, hit, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Fintype.sum_ite_eq']

/-- Inversion of the multiset overlap, including coincident endpoints. -/
theorem dot (a b c d : X) :
    factor a b c d * overlap a b c d = count c d a + count c d b := by
  rw [overlap, Finset.mul_sum]
  simp_rw [min_to_product]
  exact sum_count a b (count c d)

theorem overlap_pos (a b c d : X) :
    0 < overlap a b c d ↔ (a = c ∨ a = d) ∨ (b = c ∨ b = d) := by
  have h := dot a b c d
  have t : 0 < factor a b c d := by unfold factor; split <;> decide
  have p : 0 < overlap a b c d ↔ 0 < count c d a + count c d b := by
    rw [← h]
    exact ⟨fun k => Nat.mul_pos t k, fun k => by
      by_contra n
      rw [show overlap a b c d = 0 by omega, mul_zero] at k
      exact (lt_irrefl 0) k⟩
  rw [p]
  simp [count, hit_pos]

/-- Two incident profiles differ by the exchange of their free endpoints. -/
theorem anchored (z a b : X) : overlap z a z b = 1 + hit b a := by
  have m (k : X) : min (hit a k) (hit b k) = if k = a then hit b k else 0 := by
    by_cases h : k = a
    · rw [if_pos h, show hit a k = 1 by simp [hit, h], min_eq_right]
      unfold hit
      split <;> decide
    simp [hit, h]
  unfold overlap count
  simp_rw [min_add_add_left, m]
  rw [Finset.sum_add_distrib, Fintype.sum_ite_eq' a, show ∑ k, hit z k = 1 by simp [hit]]

theorem observed_profile (f : X → Y) (a b : X) (k : Y) :
    finiteSignedFiberMass (profile a b) f k = profile (f a) (f b) k := by
  have one (z : X) :
      (∑ x, if f x = k then (hit z x : ℝ) else 0) = (hit (f z) k : ℝ) := by
    calc
      _ = ∑ x, if x = z then (hit (f x) k : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases h : x = z <;> simp [hit, h, eq_comm]
      _ = _ := Fintype.sum_ite_eq' z _
  unfold finiteSignedFiberMass profile count
  simp only [Nat.cast_add, ← one, ← Finset.sum_add_distrib, ite_add_ite, add_zero]

variable [Fintype Y] [Fintype Z]

/-- Exact bridge from real-valued overlap defects to integer measurements. -/
theorem mass (f : X → Y) (a b c d : X) :
    finiteOverlapDefectMass (profile a b) (profile c d) f =
      (overlap (f a) (f b) (f c) (f d) : ℝ) - overlap a b c d := by
  unfold finiteOverlapDefectMass finiteOverlapDefect
  simp_rw [observed_profile]
  rw [Finset.sum_sub_distrib, ← finiteSignedCharge_eq_sum_fiberMass]
  simp only [finiteSignedCharge, finiteProfileMeet, profile, overlap, Nat.cast_sum, Nat.cast_min]

theorem mass_eq {f : X → Y} {g : X → Z} {a b c d : X} :
    finiteOverlapDefectMass (profile a b) (profile c d) f =
      finiteOverlapDefectMass (profile a b) (profile c d) g ↔
    overlap (f a) (f b) (f c) (f d) = overlap (g a) (g b) (g c) (g d) := by
  rw [mass, mass, sub_left_inj]
  exact Nat.cast_injective.eq_iff

theorem exchange (f : X → Y) {a b : X} (z : X) (h : a ≠ b) :
    finiteOverlapDefectMass (profile z a) (profile z b) f = (hit (f b) (f a) : ℝ) := by
  rw [mass, anchored, anchored, show hit b a = 0 by simp [hit, h]]
  simp

theorem exchange_pos (f : X → Y) {a b : X} (z : X) (h : a ≠ b) :
    0 < finiteOverlapDefectMass (profile z a) (profile z b) f ↔ f a = f b := by
  rw [exchange f z h]
  by_cases e : f a = f b <;> simp [hit, e]

/-- Each error interval of radius strictly less than half a unit determines
the corresponding pair measurement uniquely. -/
theorem noise {f : X → Y} {g : X → Z} {a b c d : X} {r : ℝ}
    (hf : |finiteOverlapDefectMass (profile a b) (profile c d) f - r| < 1 / 2)
    (hg : |finiteOverlapDefectMass (profile a b) (profile c d) g - r| < 1 / 2) :
    finiteOverlapDefectMass (profile a b) (profile c d) f =
      finiteOverlapDefectMass (profile a b) (profile c d) g := by
  apply mass_eq.mpr
  rw [mass, abs_sub_lt_iff] at hf hg
  have near (m n : ℕ) (t : ℝ) (h : (m : ℝ) - t < 1 / 2) (k : t - n < 1 / 2) : m ≤ n := by
    by_contra e
    have p : n + 1 ≤ m := by omega
    have q : (n : ℝ) + 1 ≤ m := by exact_mod_cast p
    linarith only [h, k, q]
  apply le_antisymm
  · apply near _ _ ((overlap a b c d : ℝ) + r) <;> linarith only [hf.1, hg.2]
  · apply near _ _ ((overlap a b c d : ℝ) + r) <;> linarith only [hg.1, hf.2]

#print axioms noise
#print axioms dot
#print axioms mass
#print axioms exchange_pos

end Edges

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction
