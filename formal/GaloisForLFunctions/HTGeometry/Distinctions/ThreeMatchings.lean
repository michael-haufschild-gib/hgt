import GaloisForLFunctions.HTGeometry.Distinctions.FourAtomAssignments

/-!
# Exactly three assignments in an exceptional fibre

Two different perfect matchings disagree at every atom. The
partner of any chosen atom therefore parametrizes the whole
fibre. One partner choice resolves the residual ambiguity.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Readings

open Feasible

variable {S T : Set (Loss B)} {F : Set (Loss C)} {a p q m : B}

variable {i j k : Item B} {e : Item B ≃ Item C} {f : B ≃o C}

namespace Incidence

variable {g : Equiv.Perm (Item B)} {l : B ≃o B} {t : Item B ≃ family B}

variable {f₁ f₂ : B ≃o B} {t' : Item B ≃ family B}

theorem Fork.different (k : Fork f₁ f₂ x) : f₁ x ≠ f₂ x := fun g =>
  k.1.image.1 (k.2.2.eq_bot_of_le g.le)

theorem agree_one (h : Ample B) (a : Function.Involutive f₁) (b : Function.Involutive f₂)
    (e : diagonal (assign f₁) = diagonal (assign f₂)) (i : IsAtom p) (t : f₁ p = f₂ p) :
    f₁ = f₂ := by
  by_contra n
  have g := diagonal_eq.mp e
  obtain ⟨x,k⟩ := witness h a b g n
  have j := k.atom a b g
  have z := k.opposite a b g
  rw [f₁.map_sup] at z
  have u := (f₂.isAtom_iff _).mpr j
  have w : Four x (f₂ x) (f₁ x) (f₁ (f₂ x)) :=
    ⟨j,u,(f₁.isAtom_iff _).mpr j,(f₁.isAtom_iff _).mpr u,k.2.1.different.symm,
      fun q => k.2.1.different (f₁.injective q.symm),z.symm⟩
  have v (x) (g : f₁ x = f₂ x) : f₁ (f₁ x) = f₂ (f₁ x) := by
    rw [a x,g,b x]
  have y : f₁ (f₂ x) ≠ f₂ (f₂ x) := by
    intro l
    have m := v _ l
    rw [l,b x] at m
    exact k.different m
  rcases w.list i with rfl|rfl|rfl|rfl
  · exact k.different t
  · exact y t
  · have j := v _ t
    rw [a x] at j
    exact k.different j
  have j := v _ t
  rw [a (f₂ x)] at j
  exact y j

theorem Four.classify (k : Four a b c d)
    (h : Perfect l) (h₁ : Perfect f₁) (h₂ : Perfect f₂)
    (l₀ : l a = b) (l₁ : f₁ a = c) (l₂ : f₂ a = d) (j : B ≃o B) :
    Perfect j ↔ j = l ∨ j = f₁ ∨ j = f₂ := by
  refine ⟨fun t => ?_,by rintro (rfl|rfl|rfl) <;> assumption⟩
  have e (g : B ≃o B) (m : Perfect g) (p : j a = g a) : j = g :=
    agree_one k.ample t.1 m.1 ((ambiguity k.ample t.1 m.1).mpr (.inr ⟨t.2,m.2⟩)) k.1 p
  rcases k.list ((j.isAtom_iff _).mpr k.1) with n|n|n|n
  · exact (t.2.moves k.1 n).elim
  · exact .inl (e _ h (n.trans l₀.symm))
  · exact .inr (.inl (e _ h₁ (n.trans l₁.symm)))
  exact .inr (.inr (e _ h₂ (n.trans l₂.symm)))

theorem Four.three (k : Four a b c d) : ∃ l g j : B ≃o B, l ≠ g ∧ l ≠ j ∧ g ≠ j ∧
    ∀ f : B ≃o B, Perfect f ↔ f = l ∨ f = g ∨ f = j := by
  obtain ⟨l,h,r⟩ := k.realize
  obtain ⟨g,t,s⟩ := k.cross.realize
  obtain ⟨j,n,m⟩ := k.flip.cross.realize
  have b₁ : b ≠ c := fun a => k.2.1.1
    ((disjoint_sup_right.mp (disjoint_sup_left.mp k.apart).2).1.eq_bot_of_le a.le)
  have b₂ : b ≠ d := fun a => k.2.1.1
    ((disjoint_sup_right.mp (disjoint_sup_left.mp k.apart).2).2.eq_bot_of_le a.le)
  refine ⟨l,g,j,?_,?_,?_,k.classify h t n r s m⟩
  · rintro rfl; exact b₁ (r.symm.trans s)
  · rintro rfl; exact b₂ (r.symm.trans m)
  rintro rfl; exact k.2.2.2.2.2.1 (s.symm.trans m)

#print axioms agree_one
#print axioms Four.classify
#print axioms Four.three

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
