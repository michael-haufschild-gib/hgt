import GaloisForLFunctions.HTGeometry.Distinctions.ReorientingAnswers

/-!
# The exact ambiguity of a symmetric orientation

If two symmetric choices differ at some but not all questions, a swap
across the boundary in one orientation followed by the same swap in
the other reverses both answers. Relabelling yields every even finite edit.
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

/-- A fixed set of answers can be reversed in every row. -/
def Shift (a : Q → Set X) (D : Set Q) :=
  ∀ S, Pattern a S → Pattern a (toggle D S)

def EvenShifts (a : Q → Set X) :=
  ∀ D : Set Q, D ∈ evenFinite Q → Shift a D

def Uniform (D : Set Q) := ∀ i j, i ∈ D ↔ j ∈ D

theorem uniform_iff : Uniform D ↔ D = ∅ ∨ D = Set.univ := by
  constructor
  · intro t
    by_cases g : D.Nonempty
    · obtain ⟨i,h⟩ := g
      exact .inr (Set.eq_univ_of_forall fun j => (t i j).mp h)
    exact .inl (Set.not_nonempty_iff_eq_empty.mp g)
  rintro (rfl|rfl) <;> exact fun _ _ => Iff.rfl

theorem no_shift (a : Q → Set X) : Shift a ∅ := by
  intro S h
  rwa [zero_toggle]

theorem Shift.combine (h : Shift a D) (b : Shift a E) : Shift a (toggle D E) := by
  intro S g
  rw [toggle_assoc]
  exact h _ (b _ g)

theorem Shift.valid (h : Shift a D) (S : Set Q) :
    Pattern a (toggle D S) ↔ Pattern a S :=
  ⟨fun g => by simpa only [toggle_twice] using h _ g,h S⟩

theorem twice_swap (i j : Q) (S : Set Q) :
    swap i j ⁻¹' (swap i j ⁻¹' S) = S := by
  ext k
  rw [Set.mem_preimage,Set.mem_preimage,swap_apply_self]

theorem Shift.conjugate (g : Shift a D) (h : Symmetric a) (i j : Q) :
    Shift a (swap i j ⁻¹' D) := by
  intro S p
  have t := h i j _ (g _ (h i j _ p))
  change Pattern a (toggle (swap i j ⁻¹' D) (swap i j ⁻¹' (swap i j ⁻¹' S))) at t
  rwa [twice_swap] at t

theorem same_polarity (h : i ∈ D ↔ j ∈ D) : swap i j ⁻¹' D = D := by
  ext k
  rw [Set.mem_preimage]
  by_cases u : k = i
  · rw [u,swap_apply_left]; exact h.symm
  by_cases v : k = j
  · rw [v,swap_apply_right]; exact h
  rw [swap_apply_of_ne_of_ne u v]

theorem opposite_polarity (h : ¬ (i ∈ D ↔ j ∈ D)) :
    toggle D (swap i j ⁻¹' D) = {i,j} := by
  ext k
  rw [mem_toggle,Set.mem_preimage,Set.mem_insert_iff,Set.mem_singleton_iff]
  by_cases u : k = i
  · rw [u,swap_apply_left]; tauto
  by_cases v : k = j
  · rw [v,swap_apply_right]; tauto
  rw [swap_apply_of_ne_of_ne u v]
  tauto

theorem signed_swap (h : Symmetric a) (i j : Q) :
    Valid (orient a D) (swap i j) ↔ Shift a (toggle D (swap i j ⁻¹' D)) := by
  rw [reorient_valid]
  constructor
  · intro l S p
    have t := l _ (h i j _ p)
    rwa [swap_signs,twice_swap] at t
  intro l S p
  rw [swap_signs]
  exact l _ (h i j _ p)

theorem shift_pair (h : Symmetric a) (g : Shift a {i,j}) (p q : Q) :
    Shift a ({swap p q i,swap p q j} : Set Q) := by
  have e : swap p q ⁻¹' ({i,j} : Set Q) = {swap p q i,swap p q j} := by
    ext k
    simp only [Set.mem_preimage,Set.mem_insert_iff,Set.mem_singleton_iff]
    have b (v : Q) : swap p q k = v ↔ k = swap p q v := by
      exact ⟨fun a => by rw [← a,swap_apply_self], fun a => by rw [a,swap_apply_self]⟩
    rw [b,b]
  exact e ▸ g.conjugate h p q

theorem one_pair (h : Symmetric a) (n : i ≠ j) (g : Shift a {i,j}) : EvenShifts a := by
  have all (p q : Q) (m : p ≠ q) : Shift a {p,q} := by
    have e := shift_pair h g i p
    have l : p ≠ swap i p j := fun b => n ((swap i p).injective
      ((swap_apply_left i p).trans b))
    rw [swap_apply_left] at e
    have k := shift_pair h e (swap i p j) q
    rwa [swap_apply_of_ne_of_ne l m,swap_apply_left] at k
  intro D v
  apply Contrast.even_induction (Shift a) (no_shift a) _ v
  intro i j S n u w _ t
  rw [Contrast.join_two n u w]
  exact (all _ _ n).combine t

theorem symmetry_after (h : Symmetric a) :
    Symmetric (orient a D) ↔ Uniform D ∨ EvenShifts a := by
  constructor
  · intro g
    refine or_iff_not_imp_left.mpr fun t => ?_
    unfold Uniform at t
    obtain ⟨i,r⟩ := not_forall.mp t
    obtain ⟨j,n⟩ := not_forall.mp r
    have b := (signed_swap h i j).mp (g i j)
    rw [opposite_polarity n] at b
    exact one_pair h (fun e => n (by rw [e])) b
  intro t i j
  rw [signed_swap h]
  by_cases b : i ∈ D ↔ j ∈ D
  · rw [same_polarity b,toggle_same]
    exact no_shift a
  rw [opposite_polarity b]
  exact (t.resolve_left (fun l => b (l _ _))) _ (Contrast.pair_even (fun e => b (by rw [e])))

#print axioms uniform_iff
#print axioms no_shift
#print axioms Shift.combine
#print axioms Shift.valid
#print axioms twice_swap
#print axioms Shift.conjugate
#print axioms same_polarity
#print axioms opposite_polarity
#print axioms signed_swap
#print axioms shift_pair
#print axioms one_pair
#print axioms symmetry_after

end Incomplete

end GaloisForLFunctions.HTGeometry.Distinctions
