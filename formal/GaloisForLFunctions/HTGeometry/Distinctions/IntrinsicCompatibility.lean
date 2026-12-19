import GaloisForLFunctions.HTGeometry.Distinctions.AllPureOrientations

/-!
# Which part of compatibility is intrinsic?

Compare movements by naming their cuts. Reorientation preserves order
independence. Across a reversed pair it exchanges a movement for one
with complementary support, and their product flips both answers.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Incomplete

variable {X Y Q P W : Type*} {x y : X} {A B T U : Set X}
  {M H N : Set (Set X)} {a b : Q → Set X} {c : P → Set X} {i j k l : Q}

open Statements.Experiments Statements.Experiments.Rows

variable {p q : X → X} {s t : Q → Q} {D E J : Set Q}


open Records Laws Equiv

variable {R S T' : Set Q} {e f : Equiv.Perm Q}

open Statements.Readings.Incidence.Changes

/-- Commutation can be determined on the recovered questions alone. -/
theorem read_order (d : Reduced a) (b : Code a p s) (c : Code a q t) :
    p ∘ q = q ∘ p ↔ t ∘ s = s ∘ t := by
  constructor
  · intro e
    exact (b.comp c).faithful d (by rw [e]; exact c.comp b)
  intro e
  exact (b.comp c).unique d (by rw [e]; exact c.comp b)

theorem same_order {r v : X → X} (d : Reduced a) (m : Reduced b)
    (g : Code a p s) (h : Code a q t) (u : Code b r s) (w : Code b v t) :
    p ∘ q = q ∘ p ↔ r ∘ v = v ∘ r := by
  rw [read_order d g h,read_order m u w]

/-- Which particular maps can be identified across the two directed systems? -/
theorem same_action [Nonempty X] (d : Reduced a) (m : Different a)
    (b : Code a p s) (c : Code (orient a D) q s) :
    p = q ↔ ∀ i, i ∈ D ↔ s i ∈ D :=
  ⟨fun e => (oriented_code b).mp (by rw [e]; exact c),
    fun t => ((oriented_code b).mpr t).unique (reorient_reduced d m D) c⟩

theorem same_exchange [Nonempty X] (d : Reduced a) (m : Different a)
    (b : Code a p (swap i j)) (c : Code (orient a D) q (swap i j)) :
    p = q ↔ (i ∈ D ↔ j ∈ D) := by
  rw [same_action d m b c]
  exact ⟨fun t => by simpa only [swap_apply_left] using t i,fun h k =>
    (Set.ext_iff.mp (same_polarity h) k).symm⟩

theorem opposite_support (d : Reduced a) (m : Different a)
    (b : Code a p (swap i j)) (c : Code (orient a D) q (swap i j))
    (u : ¬ (i ∈ D ↔ j ∈ D)) :
    moved q = (moved p)ᶜ := by
  rw [b.swap_motion d,c.swap_motion (reorient_reduced d m D)]
  apply Set.ext
  intro x
  simp only [Rows.split,Set.mem_compl_iff,Set.mem_setOf_eq,reorient_row,mem_toggle]
  tauto

theorem two_swaps (b : Code a p (swap i j)) (c : Code (orient a D) q (swap i j))
    (u : ¬ (i ∈ D ↔ j ∈ D)) (x : X) :
    row a ((q ∘ p) x) = toggle {i,j} (row a x) := by
  have r := code.mp c (p x)
  rw [reorient_row,reorient_row,code.mp b] at r
  rw [Function.comp_apply,← toggle_twice D (row a (q (p x))),r,swap_signs,
    twice_swap,opposite_polarity u]

/-- Two symmetric systems with the same named positions have the same
first moves at each named pair exactly for uniform reorientation. -/
theorem all_unchanged [Nonempty X] (d : Reduced a) (m : Different a)
    (h : Symmetric a) (k : Symmetric (orient a D)) :
    (∀ i j, i ≠ j → ∀ p q, Code a p (swap i j) → Code (orient a D) q (swap i j) → p = q) ↔
      Uniform D := by
  constructor
  · intro b i j
    by_cases n : i = j
    · rw [n]
    obtain ⟨p,c⟩ := valid.mp (h i j)
    obtain ⟨q,g⟩ := valid.mp (k i j)
    exact (same_exchange d m c g).mp (b i j n p q c g)
  exact fun t _ _ _ _ _ b c => (same_exchange d m b c).mpr (t _ _)

#print axioms read_order
#print axioms same_order
#print axioms same_action
#print axioms same_exchange
#print axioms opposite_support
#print axioms two_swaps
#print axioms all_unchanged

end Incomplete

end GaloisForLFunctions.HTGeometry.Distinctions
