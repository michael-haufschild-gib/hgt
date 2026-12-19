import GaloisForLFunctions.HTGeometry.Distinctions.WhenLogicIsVisible

/-!
# One class at a time

Keep only the nontrivial answer classes of regional erasures.
Forget even which classes came from a common test. The result
is precisely the family of nontrivial half-open intervals.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Blocks

open Answers

variable {X Y : Type*} {H K : Set (Set B)} {D E : Set B} {a p q : B}

/-- Delete the test identifiers and one-element classes. -/
def ungroup {X : Type*} (A : Set (Setoid X)) : Set (Set X) :=
  {D | D.Nontrivial ∧ ∃ R ∈ A, ∃ x, D = {y | R y x}}

def intervals (B : Type*) [BooleanAlgebra B] : Set (Set B) :=
  {D | D.Nontrivial ∧ ∃ a b, D = Set.Ioc a b}

theorem flat_member (l : r ≤ b) :
    answers (forget r) x b ↔ b ⊓ rᶜ < x ∧ x ≤ b ∨ r = ⊥ ∧ x = b := by
  rw [collision,(forget_keeps.mpr (.inl l)).eq]
  change flatten r x = b ↔ _
  by_cases n : r = ⊥
  · subst r
    rw [compl_bot,inf_top_eq,flatten,if_pos disjoint_bot_right]
    exact ⟨fun h => .inr ⟨rfl,h⟩,fun h => h.elim (fun t => (t.1.not_ge t.2).elim) And.right⟩
  have a : b ⊓ rᶜ ≤ x → b ≤ x ⊔ r := fun t =>
    cases_le (y := r) (le_sup_of_le_right inf_le_right) (le_sup_of_le_left t)
  constructor
  · intro h
    have m : ¬ Disjoint x r := by
      intro d
      rw [flatten,if_pos d] at h
      exact n (d.symm.eq_bot_of_le (l.trans h.ge))
    rw [flatten,if_neg m] at h
    left
    refine ⟨lt_of_le_of_ne ?_ (fun t => m (le_compl_iff_disjoint_right.mp
      (t.ge.trans inf_le_right))),le_sup_left.trans h.le⟩
    rw [← h,inf_sup_right,inf_compl_eq_bot,sup_bot_eq]
    exact inf_le_left
  rintro (⟨t,k⟩|⟨e,_⟩)
  · have m : ¬ Disjoint x r := fun d => t.not_ge (le_inf k d.le_compl_right)
    rw [flatten,if_neg m]
    exact le_antisymm (sup_le k l) (a t.le)
  exact (n e).elim

theorem flat_interval (l : a < b) :
    {x | answers (forget (b ⊓ aᶜ)) x b} = Set.Ioc a b := by
  have n : b ⊓ aᶜ ≠ ⊥ := mt without.mpr l.not_ge
  have e : b ⊓ (b ⊓ aᶜ)ᶜ = a := by
    rw [compl_inf,compl_compl,inf_sup_left,inf_compl_eq_bot,bot_sup_eq,inf_eq_right.mpr l.le]
  ext x
  simp only [Set.mem_setOf_eq,flat_member (show b ⊓ aᶜ ≤ b from inf_le_left),e,n,
    false_and,or_false,Set.mem_Ioc]

theorem regional_class (h : D.Nontrivial) (e : D = {y | answers (forget r) y x}) :
    ∃ a b, D = Set.Ioc a b := by
  have k : ¬Disjoint x r := by
    intro l
    have p := (isolated_iff (u := forget r) (x := x)).mpr
      (fun y t => forget_keeps.mpr (.inr (Disjoint.mono t le_rfl l).le_compl_left))
    obtain ⟨y,m,n⟩ := h.exists_ne x
    rw [e] at m
    exact n (p _ ((answers (forget r)).symm m))
  have g : (forget r).may x = x ⊔ r := if_neg k
  have n : r ≠ ⊥ := by rintro rfl; exact k disjoint_bot_right
  refine ⟨(x ⊔ r) ⊓ rᶜ,x ⊔ r,?_⟩
  rw [e]
  ext z
  have v : answers (forget r) z x ↔ answers (forget r) z (x ⊔ r) := by
    rw [collision,collision,g,(forget_keeps.mpr (Or.inl (show r ≤ x ⊔ r from le_sup_right))).eq]
  simp only [Set.mem_setOf_eq,v,flat_member (show r ≤ x ⊔ r from le_sup_right),
    n,false_and,or_false,Set.mem_Ioc]

theorem classes (B : Type*) [BooleanAlgebra B] : ungroup (basic B) = intervals B := by
  ext D
  constructor
  · rintro ⟨h,_,⟨_,⟨r,rfl⟩,rfl⟩,x,e⟩
    exact ⟨h,regional_class h e⟩
  rintro ⟨h,a,b,rfl⟩
  obtain ⟨x,k,_⟩ := h.exists_ne a
  have l := lt_of_lt_of_le k.1 k.2
  exact ⟨h,_,⟨_,⟨b ⊓ aᶜ,rfl⟩,rfl⟩,b,(flat_interval l).symm⟩

#print axioms flat_member
#print axioms flat_interval
#print axioms regional_class
#print axioms classes

end Blocks

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
