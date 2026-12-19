import GaloisForLFunctions.HTGeometry.Distinctions.TransportOfAnswers

/-!
# Recovery of logic from equality of answers on unlabelled items

The underlying items are supplied, but none of their logical
operations are. A bijection preserving the family of answer
partitions must itself respect implication. It therefore
transports every approximation and reversal.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Answers

variable {X Y : Type*} {A : Set (Setoid B)} {R T : Setoid B} {S : Set (Loss B)}

def all (B : Type*) [BooleanAlgebra B] := answers '' (Set.univ : Set (Loss B))

def basic (B : Type*) [BooleanAlgebra B] := answers '' Set.range (forget (B := B))

variable {F : Set (Loss C)} {e : B ≃ C}

theorem Preserves.order (t : Preserves e (answers '' S) (answers '' F))
    (h : Ample B) (g : Ample C) (a : regional S) (b : regional F) (x y : B) :
    e x ≤ e y ↔ x ≤ y := by
  rw [← implication h a,← implication g b,t.natural]

def ordered (e : B ≃ C) (h : ∀ x y, e x ≤ e y ↔ x ≤ y) : B ≃o C :=
  e.toOrderIso (fun _ _ t => (h _ _).mpr t) fun x y t => (h _ _).mp (by
    rw [e.apply_symm_apply,e.apply_symm_apply]; exact t)

theorem shift_loss (k : ∀ x y, e x ≤ e y ↔ x ≤ y) (u : Loss B) :
    shift e (answers u) = answers (liftOrder (ordered e k) u) := by
  let i := ordered e k
  apply Setoid.ext
  intro a b
  obtain ⟨x,rfl⟩ := e.surjective a
  obtain ⟨y,rfl⟩ := e.surjective b
  rw [shifted,collision,collision]
  change _ ↔ (liftOrder i u).may (i x) = (liftOrder i u).may (i y)
  rw [(lifted i).may,(lifted i).may,i.injective.eq_iff]

theorem preserves_all (k : ∀ x y, e x ≤ e y ↔ x ≤ y) :
    Preserves e (all B) (all C) := by
  intro R
  constructor
  · rintro ⟨v,_,t⟩
    obtain ⟨u,rfl⟩ := (liftOrder (ordered e k)).surjective v
    exact ⟨u,Set.mem_univ _,(shift e).injective ((shift_loss k u).trans t)⟩
  rintro ⟨u,_,rfl⟩
  exact ⟨_,Set.mem_univ _,(shift_loss k u).symm⟩

theorem preserves_basic (k : ∀ x y, e x ≤ e y ↔ x ≤ y) :
    Preserves e (basic B) (basic C) := by
  let i := ordered e k
  have t (x : B) : shift e (answers (forget x)) = answers (forget (i x)) :=
    (shift_loss k _).trans (congrArg answers (lifted i x))
  intro R
  constructor
  · rintro ⟨_,⟨z,rfl⟩,l⟩
    obtain ⟨x,rfl⟩ := i.surjective z
    exact ⟨_,⟨x,rfl⟩,(shift e).injective ((t x).trans l)⟩
  rintro ⟨_,⟨x,rfl⟩,rfl⟩
  exact ⟨_,⟨i x,rfl⟩,(t x).symm⟩

theorem reconstruction (h : Ample B) (g : Ample C) :
    Preserves e (all B) (all C) ↔ ∀ x y, e x ≤ e y ↔ x ≤ y :=
  ⟨fun t => t.order h g all_regional all_regional,preserves_all⟩

theorem reconstruction_basic (h : Ample B) (g : Ample C) :
    Preserves e (basic B) (basic C) ↔ ∀ x y, e x ≤ e y ↔ x ≤ y :=
  ⟨fun t => t.order h g regions_only regions_only,preserves_basic⟩

theorem action (h : Ample B) (g : Ample C) (a : regional S) (b : regional F)
    (t : Preserves e (answers '' S) (answers '' F)) {v : Loss C}
    (l : shift e (answers u) = answers v) (x : B) :
    v.may (e x) = e (u.may x) ∧ v.must (e x) = e (u.must x) ∧
      v.turn (e x) = e (u.turn x) := by
  let k := t.order h g a b
  let i := ordered e k
  have c : v = liftOrder i u := faithful (l.symm.trans (shift_loss k u))
  rw [c]
  exact ⟨(lifted i).may _ _,(lifted i).must _ _,(lifted i).turn _ _⟩

#print axioms Preserves.order
#print axioms shift_loss
#print axioms preserves_all
#print axioms preserves_basic
#print axioms reconstruction
#print axioms reconstruction_basic
#print axioms action

end Answers

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
