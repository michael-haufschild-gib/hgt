import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.MovingFibres

/-!
# Directed coarsenings

The union of the stage equivalences is already an equivalence relation.
It is the observer seen by the limit of the accumulated defects. Comparing
with a coarser terminal observer gives a sign test for one limiting pair.
For all inputs the criterion reduces to one equality test per pair of atoms.
-/

open scoped Classical
open Filter Topology
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Atomic

variable {I X Y Z : Type*} {u v : X → ℝ} {f : X → Y} {g : X → Z}
  {F : I → X → Y} {U V : I → X → ℝ}

def atom (x : X) (y : X) : ℝ := if y = x then 1 else 0

theorem weight_atom (x : X) : Weight (atom x) := by
  refine ⟨fun y => ?_, summable_of_ne_finset_zero (s := {x}) ?_⟩
  · by_cases h : y = x <;> simp [atom, h]
  intro y h
  simp only [Finset.mem_singleton] at h
  simp [atom, h]

theorem sum_atom (x : X) : (∑' y, atom x y) = 1 := by
  exact tsum_ite_eq x (fun _ => (1 : ℝ))

theorem push_atom (f : X → Y) (x : X) : push f (atom x) = atom (f x) := by
  funext y
  unfold push
  rw [tsum_eq_single x]
  · simp only [keep, atom, if_true, eq_comm]
  intro z h
  simp [keep, atom, h]

private theorem distinct_atoms {a b : X} (e : a ≠ b) (c : X) :
    min (atom a c) (atom b c) = 0 := by
  by_cases p : c = a
  · simp [atom, p, e]
  simp only [atom, if_neg p]
  exact min_eq_left ((weight_atom b).1 c)

theorem atom_defect {x y : X} (k : x ≠ y) (f : X → Y) :
    defect f (atom x) (atom y) = if f x = f y then atom (f x) else fun _ => 0 := by
  funext z
  rw [defect, push_atom, push_atom]
  simp only [distinct_atoms k, show push f (fun _ => 0) z = 0 by simp [push, keep], sub_zero]
  by_cases e : f x = f y
  · rw [if_pos e, e, min_self]
  rw [if_neg e]
  exact distinct_atoms e z

/-- Every terminal identification is already visible to the finer observer
iff every pair of atom masses passes the sign test. -/
theorem atoms_aligned_iff (h : Refines f g) :
    (∀ x y z, Aligned g f (atom x) (atom y) z) ↔ Refines g f := by
  constructor
  · intro a x y e
    by_contra k
    rcases a x y (g x) with p | p
    · have t := p (f x) ⟨x, rfl, rfl⟩
      simp [push_atom, atom, k] at t
      exact not_le.mpr zero_lt_one t
    have t := p (f y) ⟨y, rfl, e.symm⟩
    simp [push_atom, atom, Ne.symm k] at t
    exact not_le.mpr zero_lt_one t
  intro a x y z
  by_cases k : f x = f y
  · left
    intro b _
    rw [push_atom, push_atom, k]
  by_cases e : g x = z
  · right
    rintro b ⟨w, rfl, p⟩
    have neq : f w ≠ f y := fun t => k ((a x w (e.trans p.symm)).trans t)
    rw [push_atom, push_atom, atom, if_neg neq]
    exact (weight_atom (f x)).1 _
  left
  rintro b ⟨w, rfl, p⟩
  have neq : f w ≠ f x := fun t => e ((h w x t).symm.trans p)
  rw [push_atom, push_atom, atom, if_neg neq]
  exact (weight_atom (f y)).1 _

/-- Two inputs are identified at some stage. -/
def Collides (F : I → X → Y) (x y : X) : Prop := ∃ i, F i x = F i y

def classes (F : I → X → Y) (x : X) : Set X := {y | Collides F x y}

variable [Preorder I]

def Coarsening (F : I → X → Y) : Prop := ∀ i j, i ≤ j → Refines (F i) (F j)

variable [IsDirectedOrder I] [Nonempty I]

theorem class_eq (h : Coarsening F) (x y : X) :
    classes F x = classes F y ↔ Collides F x y := by
  constructor
  · intro e
    change y ∈ classes F x
    rw [e]
    exact ⟨Classical.arbitrary I, rfl⟩
  rintro ⟨i, p⟩
  apply Set.ext
  intro z
  constructor
  · rintro ⟨j, q⟩
    obtain ⟨k, a, b⟩ := exists_ge_ge i j
    exact ⟨k, (h i k a x y p).symm.trans (h j k b x z q)⟩
  rintro ⟨j, q⟩
  obtain ⟨k, a, b⟩ := exists_ge_ge i j
  exact ⟨k, (h i k a x y p).trans (h j k b y z q)⟩

theorem eventual_classes (h : Coarsening F) : Stabilizes atTop F (classes F) := by
  intro x y
  rw [class_eq h]
  by_cases c : Collides F x y
  · obtain ⟨i, p⟩ := c
    exact (eventually_ge_atTop i).mono fun j q =>
      ⟨fun e => ⟨j, e⟩, fun _ => h i j q x y p⟩
  exact Eventually.of_forall fun i => ⟨fun e => ⟨i, e⟩, fun e => (c e).elim⟩

theorem class_refines (h : Coarsening F) (p : ∀ i, Refines (F i) g) :
    Refines (classes F) g := by
  intro x y e
  obtain ⟨i, q⟩ := (class_eq h x y).mp e
  exact p i x y q

omit [IsDirectedOrder I] [Nonempty I] in
/-- A directed tower with a pointwise Hausdorff limit admits canonical
projection of all comparison data to that limit. -/
theorem limit_refines [TopologicalSpace Y] [T2Space Y] [NeBot (atTop : Filter I)]
    (h : Coarsening F) (p : ∀ x, Tendsto (fun i => F i x) atTop (𝓝 (f x))) (i : I) :
    Refines (F i) f := by
  intro x y e
  exact tendsto_nhds_unique_of_eventuallyEq (p x) (p y)
    ((eventually_ge_atTop i).mono fun j q => h i j q x y e)

/-- No extra identifications in the terminal answer. -/
def Realized (F : I → X → Y) (g : X → Z) : Prop :=
  ∀ x y, g x = g y → Collides F x y

/-- Convergence of the defect as a measure on the terminal answers. -/
def ContinuousDefect (F : I → X → Y) (g : X → Z) (U V : I → X → ℝ) (u v : X → ℝ) : Prop :=
  Tendsto (fun i => variation (projected g (F i) (U i) (V i)) (defect g u v)) atTop (𝓝 0)

theorem tower_iff (h : Coarsening F) (p : ∀ i, Refines (F i) g)
    (a : Tends atTop U u) (b : Tends atTop V v) :
    ContinuousDefect F g U V u v ↔ ∀ z, Aligned g (classes F) u v z :=
  moving_iff (eventual_classes h) a b (class_refines h p)

/-- One fixed pair can tolerate extra identifications exactly when its
eventual class imbalances have one weak sign inside every terminal class. -/
theorem fixed_iff (h : Coarsening F) (p : ∀ i, Refines (F i) g)
    (a : Weight u) (b : Weight v) :
    ContinuousDefect F g (fun _ => u) (fun _ => v) u v ↔ ∀ z, Aligned g (classes F) u v z :=
  tower_iff h p (fixed a _) (fixed b _)

theorem test_atoms (h : Coarsening F) (p : ∀ i, Refines (F i) g) :
    (∀ x y, ContinuousDefect F g (fun _ => atom x) (fun _ => atom y) (atom x) (atom y)) ↔
      Realized F g := by
  simp only [fixed_iff h p (weight_atom _) (weight_atom _)]
  rw [atoms_aligned_iff (class_refines h p)]
  simp only [Refines, Realized, class_eq h]

theorem continuous (h : Coarsening F) (p : ∀ i, Refines (F i) g) (r : Realized F g)
    (a : Tends atTop U u) (b : Tends atTop V v) : ContinuousDefect F g U V u v := by
  have q : Stabilizes atTop F g := by
    intro x y
    exact (eventual_classes h x y).mono fun _ t =>
      t.trans ⟨class_refines h p x y, fun e => (class_eq h x y).mpr (r x y e)⟩
  have e : projected g g u v = defect g u v := by
    funext z
    rw [project a.2.1 b.2.1 (fun _ _ e => e)]
    rw [tsum_eq_single z]
    · by_cases t : above g g z z
      · exact if_pos t
      have empty (w : X → ℝ) : push g w z = 0 := by
        have d : ∀ x, g x ≠ z := fun x k => t ⟨x, k, k⟩
        simp [push, keep, d]
      simp [t, defect, empty]
    intro w n
    exact if_neg (by rintro ⟨x, l, k⟩; exact n (l.symm.trans k))
  unfold ContinuousDefect
  rw [← e]
  exact (moving_projected q a b g).variation

/-- Fixed atoms already decide continuity for all varying tight inputs. -/
theorem universal_iff (h : Coarsening F) (p : ∀ i, Refines (F i) g) :
    (∀ U V u v, Tends atTop U u → Tends atTop V v → ContinuousDefect F g U V u v) ↔
      Realized F g := by
  refine ⟨fun t => (test_atoms h p).mp ?_, fun r _ _ _ _ => continuous h p r⟩
  exact fun x y => t _ _ _ _ (fixed (weight_atom x) _) (fixed (weight_atom y) _)

#print axioms atom_defect
#print axioms class_eq
#print axioms limit_refines
#print axioms fixed_iff
#print axioms test_atoms
#print axioms universal_iff

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Atomic
