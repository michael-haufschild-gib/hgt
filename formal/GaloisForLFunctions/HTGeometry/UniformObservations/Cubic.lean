import GaloisForLFunctions.HTGeometry.UniformObservations.Envelope
import Mathlib.Tactic.Abel

/-!
# Three entries are exactly what can create a missing corner

The self-return A ↦ A Aᴴ A is independent of the choice of orientation.
On two matrix units it cannot introduce a new entry. On three corners
of a rectangle it produces the fourth with coefficient one. This one
orientation-independent operation generates the full space in the
connected case, even when restricted to sums of three present units.
-/

open Matrix
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

universe u
variable {X Y E : Type u} {N : Set (Set E)} [Fintype X] [Fintype Y]

def cube (A : Matrix X Y ℂ) := triple A A A

theorem cube_transpose (A : Matrix X Y ℂ) : (cube A)ᵀ = cube Aᵀ := triple_transpose A A A

theorem triple_add_left (A B C D : Matrix X Y ℂ) :
    triple (A+B) C D = triple A C D + triple B C D := by
  simp only [triple, Matrix.add_mul]

theorem triple_add_mid (A B C D : Matrix X Y ℂ) :
    triple A (B+C) D = triple A B D + triple A C D := by
  simp only [triple, conjTranspose_add, Matrix.add_mul, Matrix.mul_add]

theorem triple_add_right (A B C D : Matrix X Y ℂ) :
    triple A B (C+D) = triple A B C + triple A B D := by
  simp only [triple, Matrix.mul_add]

theorem triple_atom (i k x : X) (j l y : Y) :
    triple (atom i j) (atom k l) (atom x y) = if j = l ∧ k = x then atom i y else 0 := by
  by_cases c : j = l
  · subst l
    by_cases r : k = x
    · subst x
      rw [if_pos ⟨rfl, rfl⟩, fill]
    rw [if_neg (fun h => r h.2), triple, atom, atom, atom, conjTranspose_single, star_one,
      single_mul_single_same, single_mul_single_of_ne _ _ _ _ r]
  rw [if_neg (fun h => c h.1), triple, atom, atom, conjTranspose_single, star_one,
    single_mul_single_of_ne _ _ _ _ c, Matrix.zero_mul]

theorem cube_atom (i : X) (j : Y) : cube (atom i j) = atom i j := fill _ _ _ _

/-- Every linear subspace already passes all two-unit tests. -/
theorem two_units {V : Submodule ℂ (Matrix X Y ℂ)} {i k : X} {j l : Y}
    (a : atom i j ∈ V) (b : atom k l ∈ V) : cube (atom i j + atom k l) ∈ V := by
  by_cases x : i = k <;> by_cases y : j = l
  · subst k l
    simp only [cube, triple_add_left, triple_add_mid, triple_add_right, fill]
    repeat' first | exact a | apply V.add_mem
  · subst k
    simp only [cube, triple_add_left, triple_add_mid, triple_add_right, triple_atom,
      y, Ne.symm y, and_self, false_and, if_true, if_false, add_zero, zero_add]
    repeat' first | exact a | exact b | apply V.add_mem
  · subst l
    simp only [cube, triple_add_left, triple_add_mid, triple_add_right, triple_atom,
      x, Ne.symm x, and_self, true_and, if_true, if_false, add_zero, zero_add]
    repeat' first | exact a | exact b | apply V.add_mem
  · simp only [cube, triple_add_left, triple_add_mid, triple_add_right, triple_atom,
      x, Ne.symm x, y, Ne.symm y, and_self, true_and, false_and, if_true, if_false,
      add_zero, zero_add]
    exact V.add_mem a b

/-- For a three-entry path the central entry occurs three times, its neighbours
twice each, and the missing entry once. -/
theorem three_units {i k : X} {j l : Y} (x : i ≠ k) (y : j ≠ l) :
    cube (atom i j + atom k j + atom k l) =
      (atom i j + atom i j) + (atom k j + atom k j + atom k j) +
      (atom k l + atom k l) + atom i l := by
  simp only [cube, triple_add_left, triple_add_mid, triple_add_right, triple_atom,
    x, x.symm, y, y.symm, and_self, true_and, false_and, if_true, if_false, add_zero, zero_add]
  abel

/-- The test uses only sums. It has no assignment of a middle factor. -/
def ThreeClosed (V : Submodule ℂ (Matrix X Y ℂ)) : Prop :=
  ∀ i j k l x y, atom i j ∈ V → atom k l ∈ V → atom x y ∈ V →
    cube (atom i j + atom k l + atom x y) ∈ V

theorem three_fill {V : Submodule ℂ (Matrix X Y ℂ)} (h : ThreeClosed V)
    {i k : X} {j l : Y} (a : atom i j ∈ V) (b : atom k j ∈ V) (c : atom k l ∈ V) :
    atom i l ∈ V := by
  by_cases x : i = k
  · exact x.symm ▸ c
  by_cases y : j = l
  · exact y ▸ a
  have q := h _ _ _ _ _ _ a b c
  rw [three_units x y] at q
  have p := V.add_mem (V.add_mem (V.add_mem a a) (V.add_mem (V.add_mem b b) b)) (V.add_mem c c)
  simpa only [add_sub_cancel_left] using V.sub_mem q p

namespace Roles

variable [Fintype E] (s : Roles N)

theorem cubic_generation (c : Connected N) (V : Submodule ℂ (Matrix s.L s.R ℂ))
    (inc : ∀ e, s.event e ∈ V) (cl : ThreeClosed V) : V = ⊤ := by
  refine full_of_atoms V fun x y => ?_
  apply (s.full_iff.mpr c x y) (fun a b => atom a b ∈ V)
  · rintro _ _ ⟨a, rfl, rfl⟩
    exact inc a
  · intro i j h
    obtain ⟨a, b, left, mid, right⟩ := (corner_iff _ _ _ _ _).mp h
    exact three_fill cl left mid right

/-- As soon as an entry is missing, tests of at most two units admit a
proper subspace containing all observations. -/
theorem two_insufficient {x : s.L} {y : s.R} (hole : ¬ s.observed x y) :
    ∃ V : Submodule ℂ (Matrix s.L s.R ℂ), V ≠ ⊤ ∧ (∀ e, s.event e ∈ V) ∧
      ∀ i j k l, atom i j ∈ V → atom k l ∈ V → cube (atom i j + atom k l) ∈ V := by
  let V : Submodule ℂ (Matrix s.L s.R ℂ) :=
    { carrier := {A | A x y = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb => show (a+b) x y = 0 from by
        rw [Matrix.add_apply, show a x y = 0 from ha, show b x y = 0 from hb, zero_add]
      smul_mem' := fun z a ha => show (z • a) x y = 0 from by
        rw [Matrix.smul_apply, show a x y = 0 from ha, smul_zero] }
  refine ⟨V, ?_, ?_, fun _ _ _ _ => two_units⟩
  · intro eq
    have h : atom x y ∈ V := eq.symm ▸ Submodule.mem_top
    change atom x y x y = 0 at h
    simp only [atom, single_apply_same, one_ne_zero] at h
  · intro e
    change s.event e x y = 0
    have miss : ¬(s.row e = x ∧ s.col e = y) := fun a => hole ⟨e, a⟩
    simp only [event, atom, single_apply, if_neg miss]

end Roles

#print axioms cube_transpose
#print axioms two_units
#print axioms three_units
#print axioms Roles.cubic_generation
#print axioms Roles.two_insufficient

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
