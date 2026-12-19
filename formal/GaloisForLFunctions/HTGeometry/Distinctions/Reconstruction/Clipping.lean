import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Towers
import Mathlib.Topology.UnitInterval

/-!
# A collision born only at a compact Hausdorff limit

Clip the unit interval at heights decreasing to zero. Every positive point
eventually agrees with one. No positive point ever agrees with zero. In the
Hausdorff quotient continuity forces the missing last identification.
The two endpoint masses therefore acquire a whole unit of overlap.
-/

open scoped Classical unitInterval
open Filter Topology
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Atomic.Clipping

def height (n : ℕ) : I :=
  ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat.le,
    div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
      (add_nonneg (Nat.cast_nonneg n) zero_le_one)⟩

def clip (n : ℕ) (x : I) : I := min x (height n)

theorem height_pos (n : ℕ) : 0 < height n :=
  Nat.one_div_pos_of_nat (n := n) (α := ℝ)

theorem height_le {i j : ℕ} (h : i ≤ j) : height j ≤ height i :=
  one_div_le_one_div_of_le (one_div_pos.mp (Nat.one_div_pos_of_nat (n := i) (α := ℝ)))
    (add_le_add_left (Nat.cast_le.mpr h) 1)

theorem height_limit : Tendsto height atTop (𝓝 0) :=
  tendsto_subtype_rng.mpr tendsto_one_div_add_atTop_nhds_zero_nat

theorem continuous_clip (n : ℕ) : Continuous (clip n) := continuous_id.min continuous_const

theorem absorb {i j : ℕ} (h : i ≤ j) (x : I) : clip j (clip i x) = clip j x := by
  rw [clip, clip, min_assoc, min_eq_right (height_le h)]
  rfl

theorem tower : Coarsening clip := by
  intro i j h x y e
  rw [← absorb h x, ← absorb h y, e]

theorem clip_limit (x : I) : Tendsto (fun i => clip i x) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := x)).min height_limit
  rw [min_eq_right (show 0 ≤ x from x.property.1)] at h
  exact h

theorem clip_zero (n : ℕ) : clip n 0 = 0 := min_eq_left (height_pos n).le

theorem clip_one (n : ℕ) : clip n 1 = height n := min_eq_right (height n).property.2

theorem endpoints_never : ¬ Collides clip 0 1 := by
  rintro ⟨i, p⟩
  rw [clip_zero, clip_one] at p
  exact (height_pos i).ne p

/-- Every continuous map to a Hausdorff space respecting all stages is constant. -/
theorem collapse {Z : Type*} [TopologicalSpace Z] [T2Space Z] {g : I → Z}
    (c : Continuous g) (p : ∀ i, Refines (clip i) g) (x : I) : g x = g 1 := by
  by_cases e : x = 0
  · rw [e]
    apply tendsto_nhds_unique_of_eventuallyEq ((c.tendsto 0).comp height_limit) tendsto_const_nhds
    refine Eventually.of_forall fun i => p i (height i) 1 ?_
    rw [clip_one, clip, min_self]
  obtain ⟨i, hi⟩ := (height_limit.eventually_lt_const (unitInterval.pos_iff_ne_zero.mpr e)).exists
  apply p i
  rw [clip_one, clip, min_eq_right hi.le]

theorem stage (i : ℕ) : defect (clip i) (atom 0) (atom 1) = fun _ => 0 := by
  rw [atom_defect zero_ne_one, if_neg (fun e => endpoints_never ⟨i, e⟩)]

theorem terminal : defect (fun _ : I => (0 : I)) (atom 0) (atom 1) = atom 0 := by
  rw [atom_defect zero_ne_one, if_pos rfl]

/-- Even the unprojected defects form a tight family on a fixed compact space.
The limiting defect is supported at the ordinary limiting answer. -/
theorem tight_jump :
    UniformlyTight (fun i => defect (clip i) (atom 0) (atom 1)) ∧
    (∀ i, (∑' y, defect (clip i) (atom 0) (atom 1) y) = 0) ∧
    (∑' y, defect (fun _ : I => (0 : I)) (atom 0) (atom 1) y) = 1 := by
  refine ⟨?_, fun i => by rw [stage, tsum_zero], by rw [terminal, sum_atom]⟩
  intro ε h
  exact ⟨∅, fun i => by simpa only [stage, tail, tsum_zero, Finset.sum_empty, sub_zero] using h⟩

/-- Projection to any continuous Hausdorff recipient retains the unit jump. -/
theorem jump {Z : Type*} [TopologicalSpace Z] [T2Space Z] {g : I → Z}
    (c : Continuous g) (p : ∀ i, Refines (clip i) g) (i : ℕ) :
    variation (projected g (clip i) (atom 0) (atom 1)) (defect g (atom 0) (atom 1)) = 1 := by
  have q (z : Z) : projected g (clip i) (atom 0) (atom 1) z = 0 := by
    rw [project (weight_atom _) (weight_atom _) (p i)]
    simp [stage]
  rw [variation, atom_defect zero_ne_one, if_pos (collapse c p 0)]
  refine (tsum_congr (g := atom (g 0)) ?_).trans (sum_atom _)
  intro z
  rw [q, zero_sub, abs_neg, abs_of_nonneg ((weight_atom _).1 z)]

#print axioms tower
#print axioms clip_limit
#print axioms collapse
#print axioms tight_jump
#print axioms jump

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Atomic.Clipping
