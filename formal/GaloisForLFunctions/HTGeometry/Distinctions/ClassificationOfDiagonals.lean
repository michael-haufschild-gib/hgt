import GaloisForLFunctions.HTGeometry.Distinctions.AmbiguousDiagonal

/-!
# The exact diagonal ambiguity

For a perfect matching of four atoms the marks are precisely
the atoms. These and only these matchings can share a diagonal.
The criterion applies to arbitrary Boolean algebras, including
those which are neither complete nor atomic.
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

theorem Paired.moves (k : Paired l) (i : IsAtom p) : l p ≠ p := by
  obtain ⟨x,y,_,_,_,e⟩ := k
  intro g
  rcases atom_test i (x ⊔ y) with a|a
  · have t := l.monotone a
    rw [g,e] at t
    exact i.1 (le_bot_iff.mp ((le_inf a t).trans inf_compl_eq_bot.le))
  have t := l.monotone a
  rw [g,map_not,e,compl_compl] at t
  exact i.1 (le_bot_iff.mp ((le_inf t a).trans inf_compl_eq_bot.le))

theorem small_orbit (a : Function.Involutive l) (p : IsAtom x)
    (b : l (x ⊔ y) = (x ⊔ y)ᶜ) (h : ¬ x ≤ z ⊔ l z) :
    z ≤ y ⊔ l y := by
  have d : Disjoint x (z ⊔ l z) := by
    exact le_compl_iff_disjoint_right.mp ((atom_test p _).resolve_left h)
  have f := d.map_orderIso l
  rw [l.map_sup,a z,sup_comm (l z)] at f
  have u : z ⊓ x = ⊥ := (Disjoint.mono le_sup_left le_rfl d.symm).eq_bot
  have v : z ⊓ l x = ⊥ := (Disjoint.mono le_sup_left le_rfl f.symm).eq_bot
  have e := split_at z (x ⊔ y)
  rw [← b,l.map_sup,inf_sup_left,inf_sup_left,u,v,bot_sup_eq,bot_sup_eq] at e
  exact e.ge.trans (sup_le_sup inf_le_right inf_le_right)

theorem marked_inside (a : Function.Involutive l) (p : IsAtom x) (k : Mark l z)
    (m : z ≤ x ⊔ l x) : IsAtom z := by
  rcases parts p ((l.isAtom_iff _).mpr p) m with t|t|t|t
  · exact (k.1 t).elim
  · exact t.symm ▸ p
  · exact t.symm ▸ (l.isAtom_iff _).mpr p
  exact (k.different (by rw [t,l.map_sup,a x,sup_comm])).elim

theorem Paired.diagonal (h : Ample B) (a : Function.Involutive l)
    (t : Paired l) : Mark l z ↔ IsAtom z := by
  refine ⟨fun k => ?_,fun i => (atom_mark h i).mpr (t.moves i)⟩
  obtain ⟨x,y,p,q,_,e⟩ := t
  by_cases c : x ≤ z ⊔ l z
  · have b : ¬ y ≤ z ⊔ l z := by
      intro g
      have w := sup_le c g
      have f := l.monotone w
      rw [e,l.map_sup,a z,sup_comm (l z)] at f
      have r := top_unique (sup_compl_eq_top.ge.trans (sup_le w f))
      exact k.2.ne (compl_unique k.disjoint.eq_bot r).symm
    exact marked_inside a p k (small_orbit a q (by rw [sup_comm y x]; exact e) b)
  exact marked_inside a q k (small_orbit a p e c)

theorem ambiguity (h : Ample B) (a : Function.Involutive f₁) (b : Function.Involutive f₂) :
    diagonal (assign f₁) = diagonal (assign f₂) ↔
      f₁ = f₂ ∨ Paired f₁ ∧ Paired f₂ := by
  rw [diagonal_eq]
  constructor
  · intro m
    exact (eq_or_ne f₁ f₂).imp_right fun e =>
      ⟨paired h a b m e,paired h b a (fun _ => (m _).symm) e.symm⟩
  rintro (rfl|⟨p,q⟩) x
  · rfl
  exact (p.diagonal h a).trans (q.diagonal h b).symm

theorem diagonal_test (h : Ample B) (a : Symmetric t) (b : Symmetric t') :
    diagonal t = diagonal t' ↔ t = t' ∨
      (∃ f : B ≃o B, Function.Involutive f ∧ Paired f ∧ t = assign f) ∧
      (∃ f : B ≃o B, Function.Involutive f ∧ Paired f ∧ t' = assign f) := by
  constructor
  · intro e
    obtain ⟨l,⟨m,k⟩,_⟩ := (classification h).mp a
    obtain ⟨g,⟨n,j⟩,_⟩ := (classification h).mp b
    rw [assigned m,assigned n] at e ⊢
    rcases (ambiguity h k j).mp e with r|⟨p,q⟩
    · exact .inl (congrArg assign r)
    exact .inr ⟨⟨_,k,p,rfl⟩,⟨_,j,q,rfl⟩⟩
  rintro (rfl|⟨⟨f,k,p,rfl⟩,⟨g,j,q,rfl⟩⟩)
  · rfl
  exact (ambiguity h k j).mpr (.inr ⟨p,q⟩)

#print axioms Paired.moves
#print axioms marked_inside
#print axioms Paired.diagonal
#print axioms ambiguity
#print axioms diagonal_test

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
