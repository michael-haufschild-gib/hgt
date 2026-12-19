import GaloisForLFunctions.HTGeometry.Distinctions.WhenLogicIsVisible

/-!
# The exceptional answer tables

When only the identity is observed, every permutation is
allowed. In the four-element algebra exactly the permutations
fixing zero preserve the observations. These are the only
exceptions to reconstruction.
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

variable {F : Set (Loss C)} {e : B ≃ C}

theorem two_tests (h : ¬Ample B) (k : regional S) :
    R ∈ answers '' S ↔ R = answers (⊥ : Loss B) ∨ R = answers (forget ⊤) := by
  constructor
  · rintro ⟨u,_,rfl⟩
    exact (small_loss h u).imp (congrArg answers) (congrArg answers)
  rintro (rfl|rfl)
  · have t : forget (⊥ : B) = ⊥ := forget_zero.mpr fun a => a.1 rfl
    exact ⟨_,t ▸ k ⊥,rfl⟩
  exact ⟨_,k _,rfl⟩

theorem one_test (h : TrivialQuestions B) (k : regional S) :
    R ∈ answers '' S ↔ R = answers (⊥ : Loss B) := by
  have a := one_loss.mpr h
  exact ⟨by rintro ⟨u,_,rfl⟩; rw [a.elim u ⊥],
    by rintro rfl; exact ⟨_,k ⊤,congrArg answers (a.elim _ _)⟩⟩

theorem exact_shift (e : B ≃ C) :
    shift e (answers (⊥ : Loss B)) = answers (⊥ : Loss C) := by
  apply Setoid.ext
  intro a b
  obtain ⟨x,rfl⟩ := e.surjective a
  obtain ⟨y,rfl⟩ := e.surjective b
  rw [shifted]
  exact e.injective.eq_iff.symm

theorem top_answers : answers (forget ⊤) x y ↔ (x = ⊥ ↔ y = ⊥) := by
  by_cases n : y = ⊥
  · subst y
    rw [iff_true_intro (show (⊥ : B) = ⊥ from rfl),iff_true]
    exact ⟨fun l => isolated_bound.mpr
      (show forget (⊤ : B) ≤ forget ⊥ᶜ by rw [compl_bot]) x
        ((answers (forget ⊤)).symm l),by rintro rfl; rfl⟩
  rw [inside_fiber n le_top,iff_false_intro n,iff_false,and_iff_left (show x ≤ ⊤ from le_top)]

theorem top_shift (k : e ⊥ = ⊥) : shift e (answers (forget ⊤)) = answers (forget ⊤) := by
  apply Setoid.ext
  intro a b
  obtain ⟨x,rfl⟩ := e.surjective a
  obtain ⟨y,rfl⟩ := e.surjective b
  rw [shifted,top_answers,top_answers,← k,e.injective.eq_iff,e.injective.eq_iff]

theorem trivial_symmetries (h : TrivialQuestions B) (g : TrivialQuestions C)
    (a : regional S) (b : regional F) : Preserves e (answers '' S) (answers '' F) := by
  intro R
  rw [one_test g b,one_test h a,← exact_shift e,(shift e).injective.eq_iff]

theorem square_symmetries (h : Square B) (g : Square C) (a : regional S) (b : regional F) :
    Preserves e (answers '' S) (answers '' F) ↔ e ⊥ = ⊥ := by
  refine ⟨fun k => (zero_iff g.2 b).mp ((k.zero _).mpr ((zero_iff h.2 a).mpr rfl)),?_⟩
  intro k R
  rw [two_tests g.1 b,two_tests h.1 a,← exact_shift e,← top_shift k,
    (shift e).injective.eq_iff,(shift e).injective.eq_iff]

theorem Preserves.trivial (t : Preserves e (answers '' S) (answers '' F))
    (a : regional S) (b : regional F) (h : TrivialQuestions B) : TrivialQuestions C := by
  apply trivial_iff.mpr
  intro w
  obtain ⟨R,l⟩ := (shift e).surjective (answers (forget (⊤ : C)))
  have k := (one_test h a).mp ((t R).mp (l.symm ▸
    (show answers (forget ⊤) ∈ answers '' F from ⟨_,b _,rfl⟩)))
  rw [k,exact_shift] at l
  exact wide.mpr w (faithful l.symm)

theorem exceptions (h : ¬Ample B) (a : regional S) (b : regional F) :
    Preserves e (answers '' S) (answers '' F) ↔
      TrivialQuestions B ∧ TrivialQuestions C ∨ Square B ∧ Square C ∧ e ⊥ = ⊥ := by
  constructor
  · intro t
    by_cases m : TrivialQuestions B
    · exact .inl ⟨m,t.trivial a b m⟩
    have s : Square B := ⟨h,by_contra fun w => m (trivial_iff.mpr w)⟩
    have q : Square C := ⟨mt (t.ample a b).mpr h,
      by_contra fun w => m (t.symm.trivial b a (trivial_iff.mpr w))⟩
    exact .inr ⟨s,q,(square_symmetries s q a b).mp t⟩
  rintro (⟨l,r⟩|⟨l,r,z⟩)
  · exact trivial_symmetries l r a b
  exact (square_symmetries l r a b).mpr z

#print axioms two_tests
#print axioms one_test
#print axioms top_answers
#print axioms trivial_symmetries
#print axioms square_symmetries
#print axioms exceptions

end Answers

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
