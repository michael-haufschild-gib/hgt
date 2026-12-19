import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Atomic overlap under changes of observer

On an arbitrary set, summable nonnegative functions represent finite atomic
measures. Compare different stages on a common coarsening by restricting
both inputs to one terminal fibre at a time. This is exactly the pushforward
of the stage defect. The residual vanishes precisely when all finer classes
in that fibre have imbalances of one sign.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Atomic

variable {X Y Z : Type*} {u v : X → ℝ} {f : X → Y} {g : X → Z}

/-- A positive finite atomic measure, without a prescribed total mass. -/
def Weight (u : X → ℝ) : Prop := (∀ x, 0 ≤ u x) ∧ Summable u

/-- The input restricted to one answer class. -/
def keep (g : X → Z) (z : Z) (u : X → ℝ) (x : X) : ℝ :=
  if g x = z then u x else 0

def push (f : X → Y) (u : X → ℝ) (y : Y) : ℝ := ∑' x, keep f y u x

def capacity (f : X → Y) (u v : X → ℝ) : ℝ := ∑' y, min (push f u y) (push f v y)

/-- The overlap created at each observed answer. -/
def defect (f : X → Y) (u v : X → ℝ) (y : Y) : ℝ :=
  min (push f u y) (push f v y) - push f (fun x => min (u x) (v x)) y

/-- Read the overlap created by a finer partition on a common coarser space. -/
def projected (g : X → Z) (f : X → Y) (u v : X → ℝ) (z : Z) : ℝ :=
  capacity f (keep g z u) (keep g z v) - push g (fun x => min (u x) (v x)) z

def Refines (f : X → Y) (g : X → Z) : Prop := ∀ x y, f x = f y → g x = g y

theorem Weight.minimum (hu : Weight u) (hv : Weight v) :
    Weight (fun x => min (u x) (v x)) :=
  let p := fun x => le_min (hu.1 x) (hv.1 x)
  ⟨p, Summable.of_nonneg_of_le p (fun _ => min_le_left _ _) hu.2⟩

theorem Weight.keep (hu : Weight u) (g : X → Z) (z : Z) : Weight (keep g z u) := by
  refine ⟨fun x => ?_, (hu.2.indicator (g ⁻¹' {z})).congr (fun x => ?_)⟩
  · by_cases h : g x = z <;> simp [Atomic.keep, h, hu.1 x]
  simp only [Atomic.keep, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]

theorem push_sum (f : X → Y) (hu : Summable u) :
    HasSum (push f u) (∑' x, u x) := by
  unfold push keep
  simpa only [tsum_subtype, Set.indicator_apply,
    Set.mem_preimage, Set.mem_singleton_iff] using! hu.hasSum.tsum_fiberwise f

theorem Weight.push (hu : Weight u) (f : X → Y) : Weight (push f u) :=
  ⟨fun y => tsum_nonneg (hu.keep f y).1, (push_sum f hu.2).summable⟩

theorem Weight.le_push (hu : Weight u) (f : X → Y) (x : X) : u x ≤ Atomic.push f u (f x) := by
  have p := hu.keep f (f x)
  simpa only [Atomic.keep, if_true, Atomic.push] using p.2.le_tsum x (fun y _ => p.1 y)

theorem push_mono (hu : Weight u) (hv : Weight v) (h : u ≤ v) (f : X → Y) (y : Y) :
    push f u y ≤ push f v y := by
  refine (hu.keep f y).2.tsum_le_tsum (fun x => ?_) (hv.keep f y).2
  by_cases p : f x = y <;> simp [keep, p, h x]

theorem defect_nonneg (hu : Weight u) (hv : Weight v) (f : X → Y) (y : Y) :
    0 ≤ defect f u v y :=
  sub_nonneg.mpr (le_min
    (push_mono (hu.minimum hv) hu (fun _ => min_le_left _ _) f y)
    (push_mono (hu.minimum hv) hv (fun _ => min_le_right _ _) f y))

theorem Weight.defect (hu : Weight u) (hv : Weight v) (f : X → Y) :
    Weight (defect f u v) :=
  ⟨defect_nonneg hu hv f, ((hu.push f).minimum (hv.push f)).2.sub
    ((hu.minimum hv).push f).2⟩

theorem total (hu : Weight u) (hv : Weight v) (f : X → Y) :
    (∑' y, defect f u v y) = capacity f u v - ∑' x, min (u x) (v x) := by
  unfold defect capacity
  rw [((hu.push f).minimum (hv.push f)).2.tsum_sub ((hu.minimum hv).push f).2,
    (push_sum f (hu.minimum hv).2).tsum_eq]

theorem min_keep (g : X → Z) (z : Z) (u v : X → ℝ) :
    (fun x => min (keep g z u x) (keep g z v x)) =
      keep g z (fun x => min (u x) (v x)) := by
  funext x
  by_cases h : g x = z <;> simp [keep, h]

theorem projected_total (hu : Weight u) (hv : Weight v) (g : X → Z) (f : X → Y) (z : Z) :
    projected g f u v z = ∑' y, defect f (keep g z u) (keep g z v) y := by
  rw [total (hu.keep g z) (hv.keep g z), min_keep]
  rfl

/-- The map on occupied labels can be specified by its graph, avoiding a
choice of output for empty fibres. -/
def above (g : X → Z) (f : X → Y) (z : Z) (y : Y) : Prop :=
  ∃ x, f x = y ∧ g x = z

theorem push_keep (h : Refines f g) (u : X → ℝ) (z : Z) (y : Y) :
    push f (keep g z u) y = if above g f z y then push f u y else 0 := by
  by_cases p : above g f z y
  · rw [if_pos p]
    obtain ⟨a, ha, hz⟩ := p
    apply tsum_congr
    intro x
    by_cases e : f x = y
    · simp [keep, e, (h x a (e.trans ha.symm)).trans hz]
    simp [keep, e]
  rw [if_neg p, ← tsum_zero (β := X) (α := ℝ)]
  apply tsum_congr
  intro x
  by_cases e : f x = y
  · have q : g x ≠ z := fun r => p ⟨x, e, r⟩
    simp [keep, q]
  simp [keep, e]

/-- Projection really sums the original defects at the finer labels. -/
theorem project (hu : Weight u) (hv : Weight v) (h : Refines f g) (z : Z) :
    projected g f u v z = ∑' y, if above g f z y then defect f u v y else 0 := by
  rw [projected_total hu hv]
  apply tsum_congr
  intro y
  unfold defect
  rw [min_keep, push_keep h, push_keep h, push_keep h]
  by_cases e : above g f z y <;> simp [e]

theorem capacity_le (hu : Weight u) (hv : Weight v) (f : X → Y) :
    capacity f u v ≤ min (∑' x, u x) (∑' x, v x) := by
  have t := ((hu.push f).minimum (hv.push f)).2
  rw [← (push_sum f hu.2).tsum_eq, ← (push_sum f hv.2).tsum_eq]
  exact le_min (t.tsum_le_tsum (fun _ => min_le_left _ _) (hu.push f).2)
    (t.tsum_le_tsum (fun _ => min_le_right _ _) (hv.push f).2)

private theorem min_total (hu : Weight u) (hv : Weight v) :
    (∑' x, min (u x) (v x)) = (∑' x, u x) ↔ u ≤ v := by
  refine ⟨fun e x => ?_, fun p => tsum_congr fun x => min_eq_left (p x)⟩
  by_contra! h
  have m : min (u x) (v x) < u x := (min_le_right _ _).trans_lt h
  exact ((hu.minimum hv).2.tsum_lt_tsum (fun _ => min_le_left _ _) m hu.2).ne e

/-- Equality in the overlap bound is exactly absence of opposite signs. -/
theorem capacity_full (hu : Weight u) (hv : Weight v) (f : X → Y) :
    capacity f u v = min (∑' x, u x) (∑' x, v x) ↔
      push f u ≤ push f v ∨ push f v ≤ push f u := by
  rw [← (push_sum f hu.2).tsum_eq, ← (push_sum f hv.2).tsum_eq]
  have a := hu.push f
  have b := hv.push f
  have right : capacity f u v = (∑' y, push f v y) ↔ push f v ≤ push f u := by
    rw [← min_total b a]
    simp only [capacity, min_comm]
  constructor
  · intro e
    rcases le_total (∑' y, push f u y) (∑' y, push f v y) with p | p
    · rw [min_eq_left p] at e
      exact Or.inl ((min_total a b).mp e)
    rw [min_eq_right p] at e
    exact Or.inr (right.mp e)
  rintro (h | h)
  · rw [min_eq_left (a.2.tsum_le_tsum h b.2)]
    exact (min_total a b).mpr h
  rw [min_eq_right (b.2.tsum_le_tsum h a.2)]
  exact right.mpr h

theorem projected_bounds (hu : Weight u) (hv : Weight v) (g : X → Z) (f : X → Y) (z : Z) :
    0 ≤ projected g f u v z ∧ projected g f u v z ≤ defect g u v z := by
  constructor
  · rw [projected_total hu hv]
    exact tsum_nonneg (defect_nonneg (hu.keep g z) (hv.keep g z) f)
  exact sub_le_sub_right (capacity_le (hu.keep g z) (hv.keep g z) f) _

theorem Weight.projected (hu : Weight u) (hv : Weight v) (g : X → Z) (f : X → Y) :
    Weight (projected g f u v) :=
  let p := fun z => projected_bounds hu hv g f z
  ⟨fun z => (p z).1, Summable.of_nonneg_of_le (fun z => (p z).1) (fun z => (p z).2)
    (hu.defect hv g).2⟩

/-- All fine classes inside one terminal class have the same weak sign. -/
def Aligned (g : X → Z) (f : X → Y) (u v : X → ℝ) (z : Z) : Prop :=
  (∀ y, above g f z y → push f u y ≤ push f v y) ∨
  (∀ y, above g f z y → push f v y ≤ push f u y)

private theorem push_keep_le (h : Refines f g) (u v : X → ℝ) (z : Z) :
    push f (keep g z u) ≤ push f (keep g z v) ↔
      ∀ y, above g f z y → push f u y ≤ push f v y := by
  constructor
  · intro a y b
    simpa only [push_keep h, if_pos b] using a y
  intro a y
  rw [push_keep h, push_keep h]
  by_cases b : above g f z y
  · simpa only [if_pos b] using a y b
  simp [b]

theorem projected_full (hu : Weight u) (hv : Weight v) (h : Refines f g) (z : Z) :
    projected g f u v z = defect g u v z ↔ Aligned g f u v z := by
  unfold projected defect Aligned
  rw [sub_left_inj, ← push_keep_le h, ← push_keep_le h]
  exact capacity_full (hu.keep g z) (hv.keep g z) f

#print axioms project
#print axioms projected_full
#print axioms Weight.projected

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Atomic
