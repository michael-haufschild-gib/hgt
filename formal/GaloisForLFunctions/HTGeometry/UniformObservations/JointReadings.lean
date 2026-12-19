import GaloisForLFunctions.HTGeometry.UniformObservations.Intersections
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Simultaneous consistency and counts of joint readings

Pairwise consistency suffices for any finite list of positive tests. A
nonempty intersection is a whole cell. Preserving pairwise comparisons
therefore also preserves counts with arbitrary negative tests.
-/

open Finset
open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations

variable {I X Y : Type*}

/-- Saturation of the common divisor bound, by cancellation alone. -/
private theorem distribute {a : ℕ} (ha : 0 < a) (b c : ℕ) :
    (a.lcm b).gcd (a.lcm c) ∣ a.lcm (b.gcd c) := by
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.gcd_pos_of_pos_left (b.gcd c) ha)
  rw [Nat.lcm_mul_gcd, ← Nat.gcd_mul_left a b c]
  apply Nat.dvd_gcd
  · rw [← Nat.lcm_mul_gcd a b]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
  · rw [← Nat.lcm_mul_gcd a c]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))

def radius (n : ℕ) (d : I → ℕ) (s : Finset I) : ℕ := n.gcd (s.gcd d)

theorem radius_dvd (n : ℕ) (d : I → ℕ) (s : Finset I) : radius n d s ∣ n :=
  Nat.gcd_dvd_left _ _

private theorem radius_insert (n : ℕ) (d : I → ℕ) (a : I) (s : Finset I) :
    radius n d (insert a s) = (d a).gcd (radius n d s) := by
  unfold radius
  rw [Finset.gcd_insert]
  change n.gcd ((d a).gcd (s.gcd d)) = _
  rw [← Nat.gcd_assoc, Nat.gcd_comm n (d a), Nat.gcd_assoc]

/-- Pairwise consistency expressed solely in terms of the chosen centres. -/
def Compatible (T : Table X) (f : I → X) (d : I → ℕ) (s : Finset I) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, T ((d a).lcm (d b)) (f a) (f b)

variable [Fintype X]

def region (T : Table X) (f : I → X) (d : I → ℕ) (s : Finset I) : Finset X :=
  univ.filter fun z => ∀ a ∈ s, T (d a) (f a) z

def pattern (T : Table X) (f : I → X) (d : I → ℕ) (s t : Finset I) : Finset X :=
  (region T f d s).filter fun z => ∀ a ∈ t, ¬ T (d a) (f a) z

variable {T : Table X} {f : I → X} {d : I → ℕ} {s t : Finset I} {z : X}

@[simp] theorem mem_region : z ∈ region T f d s ↔ ∀ a ∈ s, T (d a) (f a) z := by
  simp only [region, mem_filter, mem_univ, true_and]

theorem mem_pattern : z ∈ pattern T f d s t ↔
    (∀ a ∈ s, T (d a) (f a) z) ∧ ∀ a ∈ t, ¬ T (d a) (f a) z := by
  rw [pattern, mem_filter, mem_region]

private theorem mem_region_insert {a : I} : z ∈ region T f d (insert a s) ↔
    T (d a) (f a) z ∧ z ∈ region T f d s := by
  simp only [mem_region, forall_mem_insert]

variable [Nonempty X]

/-- Once a point meets the constraints, its entire cell is precisely the solution set. -/
theorem Optimal.region_cell (h : Optimal T) (hd : ∀ a, d a ∣ Fintype.card X)
    (hz : z ∈ region T f d s) :
    region T f d s = cell (T (radius (Fintype.card X) d s)) z := by
  induction s using Finset.induction_on with
  | empty =>
    rw [radius, gcd_empty, Nat.gcd_zero_right, h.indiscrete]
    ext w
    simp only [mem_region, notMem_empty, false_implies, implies_true, mem_cell, true_iff]
    exact Setoid.eq_top_iff.mp rfl _ _
  | @insert a s _ ih =>
    obtain ⟨ha, hs⟩ := mem_region_insert.mp hz
    rw [radius_insert, ← h.inf_eq (hd a) (radius_dvd _ _ _)]
    ext w
    rw [mem_region_insert, ih hs, mem_cell, mem_cell]
    change T (d a) (f a) w ∧ _ ↔ T (d a) z w ∧ _
    exact and_congr_left' ⟨fun r => (T _).iseqv.trans ((T _).iseqv.symm ha) r,
      fun r => (T _).iseqv.trans ha r⟩

private theorem combine (h : Optimal T) (hd : ∀ a, d a ∣ Fintype.card X)
    {i : ℕ} (hi : i ∣ Fintype.card X) (s : Finset I) (x z : X)
    (p : ∀ b ∈ s, T (i.lcm (d b)) x z) :
    T (i.lcm (radius (Fintype.card X) d s)) x z := by
  induction s using Finset.induction_on with
  | empty =>
    rw [radius, gcd_empty, Nat.gcd_zero_right, Nat.lcm_eq_right hi, h.indiscrete]
    exact Setoid.eq_top_iff.mp rfl _ _
  | @insert a s _ ih =>
    rw [radius_insert]
    have ra := p a (mem_insert_self _ _)
    have rs := ih (fun b hb => p b (mem_insert_of_mem hb))
    have hb := Nat.lcm_dvd hi (hd a)
    have hc := Nat.lcm_dvd hi (radius_dvd _ d s)
    have g := (h.inf_eq hb hc)
    have both : (T (i.lcm (d a)) ⊓ T (i.lcm (radius (Fintype.card X) d s))) x z := ⟨ra,rs⟩
    rw [g] at both
    have hbc := dvd_trans (Nat.gcd_dvd_left _ (radius (Fintype.card X) d s)) (hd a)
    exact Setoid.le_def.mp ((h.refines_iff
      (dvd_trans (Nat.gcd_dvd_left _ (i.lcm (radius (Fintype.card X) d s))) hb)
      (Nat.lcm_dvd hi hbc)).mpr (distribute (h.uniform hi).pos _ _)) both

/-- Pairwise consistency is sufficient. No higher consistency input is needed. -/
theorem Optimal.region_nonempty_iff (h : Optimal T) (hd : ∀ a, d a ∣ Fintype.card X)
    (f : I → X) (s : Finset I) : (region T f d s).Nonempty ↔ Compatible T f d s := by
  constructor
  · rintro ⟨z, hz⟩ a ha b hb
    have q := mem_region.mp hz
    exact (h.compose_iff (hd a) (hd b) _ _).mp ⟨z, q _ ha, (T _).iseqv.symm (q _ hb)⟩
  · intro p
    induction s using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary X, mem_region.mpr fun _ h => (notMem_empty _ h).elim⟩
    | @insert a s _ ih =>
      obtain ⟨z, hz⟩ := ih (fun u hu v hv => p u (mem_insert_of_mem hu) v (mem_insert_of_mem hv))
      have walk := combine h hd (hd a) s (f a) z (fun b hb => by
        have le := (h.refines_iff (hd b) (Nat.lcm_dvd (hd a) (hd b))).mpr
          (Nat.dvd_lcm_right _ _)
        exact (T _).iseqv.trans (p _ (mem_insert_self _ _) _ (mem_insert_of_mem hb))
          (Setoid.le_def.mp le (mem_region.mp hz _ hb)))
      obtain ⟨w, wa, wz⟩ := (h.compose_iff (hd a) (radius_dvd _ d s) _ _).mpr walk
      refine ⟨w, mem_region_insert.mpr ⟨wa, ?_⟩⟩
      rw [h.region_cell hd hz, mem_cell]
      exact (T _).iseqv.symm wz

theorem Optimal.region_card (h : Optimal T) (hd : ∀ a, d a ∣ Fintype.card X)
    (f : I → X) (s : Finset I) :
    (region T f d s).card = if Compatible T f d s then radius (Fintype.card X) d s else 0 := by
  split
  · next p =>
    obtain ⟨z, hz⟩ := (h.region_nonempty_iff hd f s).mpr p
    rw [h.region_cell hd hz, h.uniform (radius_dvd _ _ _) z]
  · next p =>
    exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (mt (h.region_nonempty_iff hd f s).mp p))

omit [Nonempty X] in
private theorem pattern_split (T : Table X) (f : I → X) (d : I → ℕ) (s t : Finset I) (a : I) :
    (pattern T f d (insert a s) t).card + (pattern T f d s (insert a t)).card =
      (pattern T f d s t).card := by
  let p := fun z => T (d a) (f a) z
  have yes : pattern T f d (insert a s) t = (pattern T f d s t).filter p := by
    ext z
    simp only [mem_pattern, mem_filter, forall_mem_insert, p]
    tauto
  have no : pattern T f d s (insert a t) = (pattern T f d s t).filter (fun z => ¬ p z) := by
    ext z
    simp only [mem_pattern, mem_filter, forall_mem_insert, p]
    tauto
  rw [yes, no, card_filter_add_card_filter_not]

variable [Fintype Y] [Nonempty Y] {U : Table Y}

/-- The pair relations determine the number of extensions of every signed pattern. -/
theorem pattern_card_eq (h : Optimal T) (g : Optimal U) (eq : Fintype.card X = Fintype.card Y)
    (hd : ∀ a, d a ∣ Fintype.card X) (f : I → X) (k : I → Y)
    (same : ∀ a b, T ((d a).lcm (d b)) (f a) (f b) ↔ U ((d a).lcm (d b)) (k a) (k b))
    (s t : Finset I) : (pattern T f d s t).card = (pattern U k d s t).card := by
  induction t using Finset.induction_on generalizing s with
  | empty =>
    have e : Compatible T f d s ↔ Compatible U k d s := by
      unfold Compatible
      simp_rw [same]
    have hd' : ∀ a, d a ∣ Fintype.card Y := fun a => eq ▸ hd a
    simp only [pattern, notMem_empty, false_implies, implies_true, filter_true,
      h.region_card hd f s, g.region_card hd' k s, eq, e]
  | @insert a t _ ih =>
    apply Nat.add_left_cancel (n := (pattern T f d (insert a s) t).card)
    rw [pattern_split, ih (insert a s), pattern_split, ih s]

#print axioms Optimal.region_nonempty_iff
#print axioms Optimal.region_card
#print axioms pattern_card_eq

end GaloisForLFunctions.HTGeometry.UniformObservations
