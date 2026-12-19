import GaloisForLFunctions.HTGeometry.UniformObservations.Linearization
import GaloisForLFunctions.HTGeometry.UniformObservations.Ternary

/-!
# Recovering feasibility by a cubic identity

For indicator matrices the alternating product counts triples. Its
support is the alternating passage recovered from positive incidences.
An indicator survives its own cubic product unchanged iff its graph is
a partial matching. With the source alternatives marked this recovers
the entire joint feasibility table.
-/

open Finset Matrix
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

open Passage

universe u
variable {E X Y : Type u} {N : Set (Set E)}

/-- At most one entry in each row and in each column. -/
def Matching (A : Incidence X Y) : Prop :=
  (∀ ⦃x y z⦄, A x y → A x z → y = z) ∧ (∀ ⦃x y z⦄, A x z → A y z → x = y)

def entries (l : E → X) (r : E → Y) (s : Set E) : Incidence X Y :=
  fun x y => ∃ a ∈ s, l a = x ∧ r a = y

theorem matching_iff {l : E → X} {r : E → Y} (inj : Function.Injective fun e => (l e, r e))
    (s : Set E) : Matching (entries l r s) ↔ Set.InjOn l s ∧ Set.InjOn r s := by
  constructor
  · rintro ⟨row, col⟩
    refine ⟨fun a ha b hb h => inj (Prod.ext h ?_), fun a ha b hb h => inj (Prod.ext ?_ h)⟩
    · exact row ⟨a, ha, rfl, rfl⟩ ⟨b, hb, h.symm, rfl⟩
    · exact col ⟨a, ha, rfl, rfl⟩ ⟨b, hb, rfl, h.symm⟩
  · rintro ⟨left, right⟩
    constructor
    · rintro x y z ⟨a, ha, rfl, rfl⟩ ⟨b, hb, e, rfl⟩
      exact congrArg r (left ha hb e.symm)
    · rintro x y z ⟨a, ha, rfl, rfl⟩ ⟨b, hb, rfl, e⟩
      exact congrArg l (right ha hb e.symm)

abbrev Paths (A B C : Incidence X Y) (x : X) (y : Y) :=
  {p : X × Y // A x p.2 ∧ B p.1 p.2 ∧ C p.1 y}

variable [Fintype X] [Fintype Y]

def triple (A B C : Matrix X Y ℂ) : Matrix X Y ℂ := A * Bᴴ * C

theorem triple_transpose (A B C : Matrix X Y ℂ) :
    (triple A B C)ᵀ = triple Cᵀ Bᵀ Aᵀ := by
  rw [triple, triple, transpose_mul, transpose_mul, conjTranspose_transpose,
    transpose_conjTranspose, Matrix.mul_assoc]

theorem triple_mask (A B C : Incidence X Y) (x : X) (y : Y) :
    triple (mask A) (mask B) (mask C) x y = (Fintype.card (Paths A B C x y) : ℂ) := by
  rw [triple, Matrix.mul_apply, Fintype.card_subtype, ← sum_boole, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [mask, Matrix.of_apply, conjTranspose_apply, apply_ite star, star_one, star_zero,
    ite_mul, one_mul, zero_mul, ite_and]

theorem triple_support (A B C : Incidence X Y) (x : X) (y : Y) :
    triple (mask A) (mask B) (mask C) x y ≠ 0 ↔ corner A B C x y := by
  rw [triple_mask, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Fintype.card_pos_iff, corner_iff]
  exact ⟨fun ⟨p⟩ => ⟨_, _, p.property⟩, fun ⟨a, b, h⟩ => ⟨⟨(a,b), h⟩⟩⟩

/-- Boolean support alone allows solid rectangles. Triple multiplicities detect
every repeated row or column, including within such a rectangle. -/
theorem fixed_iff (A : Incidence X Y) :
    triple (mask A) (mask A) (mask A) = mask A ↔ Matching A := by
  constructor
  · intro h
    have one {x y} (a : A x y) (p q : Paths A A A x y) : p = q := by
      have v := congrArg (fun M : Matrix X Y ℂ => M x y) h
      change triple _ _ _ x y = mask A x y at v
      rw [triple_mask, mask, Matrix.of_apply, if_pos a] at v
      have eq : Fintype.card (Paths A A A x y) = 1 := by exact_mod_cast v
      exact Fintype.card_le_one_iff.mp eq.le p q
    constructor
    · intro x y z a b
      exact congrArg (fun p => p.val.2)
        (one a ⟨(x,y), a, a, a⟩ ⟨(x,z), b, b, a⟩)
    · intro x y z a b
      exact congrArg (fun p => p.val.1)
        (one a ⟨(x,z), a, a, a⟩ ⟨(y,z), a, b, b⟩)
  · rintro ⟨row, col⟩
    apply Matrix.ext
    intro x y
    rw [triple_mask, mask, Matrix.of_apply]
    by_cases a : A x y
    · have eq : Fintype.card (Paths A A A x y) = 1 := by
        refine Fintype.card_eq_one_iff.mpr ⟨⟨(x,y), a, a, a⟩, ?_⟩
        rintro ⟨⟨i, j⟩, l, _, r⟩
        exact Subtype.ext (Prod.ext (col r a) (row l a))
      rw [if_pos a, eq, Nat.cast_one]
    · have eq : Fintype.card (Paths A A A x y) = 0 := by
        apply Fintype.card_eq_zero_iff.mpr
        refine ⟨?_⟩
        rintro ⟨⟨i, j⟩, l, m, r⟩
        have e : j = y := row m r
        exact a (e ▸ l)
      rw [if_neg a, eq, Nat.cast_zero]

/-- Exact recognition of presentations, with no multiplication on the input alternatives. -/
theorem presents_iff_cubic {l : E → X} {r : E → Y} (inj : Function.Injective fun e => (l e, r e)) :
    Presents N l r ↔ ∀ s, s ∈ N ↔
      triple (mask (entries l r s)) (mask (entries l r s)) (mask (entries l r s)) =
        mask (entries l r s) := by
  simp only [fixed_iff, matching_iff inj, Presents, and_iff_right inj]

namespace Roles

variable [Fintype E] (s : Roles N)

def record (t : Set E) := mask (entries s.row s.col t)

theorem recover (h : Flag N) (t : Set E) :
    t ∈ N ↔ triple (s.record t) (s.record t) (s.record t) = s.record t :=
  (presents_iff_cubic s.separates).mp (s.presents h) t

end Roles

#print axioms triple_transpose
#print axioms triple_mask
#print axioms triple_support
#print axioms fixed_iff
#print axioms presents_iff_cubic
#print axioms Roles.recover

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
