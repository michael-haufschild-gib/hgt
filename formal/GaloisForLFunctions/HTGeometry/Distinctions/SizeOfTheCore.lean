import GaloisForLFunctions.HTGeometry.Distinctions.TwoSidedRegions

/-!
# The size threshold for recovery from compatibility

Wide means at least two nonzero disjoint parts. Visibility
requires two parts on each side. A strict inclusion between
visible regions requires one further part.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Profiles

variable {p q t : Core B} {e : Core B ≃o Core C}

theorem divisible :
    Wide r ↔ ∃ a b : B, a ≠ ⊥ ∧ b ≠ ⊥ ∧ Disjoint a b ∧ a ⊔ b = r := by
  constructor
  · intro h
    obtain ⟨x,m⟩ := changes (wide.mpr h)
    rw [forget_keeps] at m
    exact ⟨r ⊓ x,r ⊓ xᶜ,fun e => m (.inr (disjoint_iff.mpr e).le_compl_right),
      fun e => m (.inl (without.mpr e)),
      Disjoint.mono inf_le_right inf_le_right disjoint_compl_right,split_at _ _⟩
  rintro ⟨a,b,n,k,d,rfl⟩
  refine ⟨fun e => n (le_bot_iff.mp (le_sup_left.trans e.le)),fun h => ?_⟩
  have l := (h.le_iff_eq n).mp le_sup_left
  exact k <| le_bot_iff.mp ((le_inf (le_sup_right.trans l.ge) le_rfl).trans d.eq_bot.le)

theorem four_parts :
    Nonempty (Core B) ↔ ∃ r s : B, Wide r ∧ Wide s ∧ Disjoint r s := by
  refine ⟨fun ⟨p⟩ => ⟨_,_,p.property.1,p.property.2,disjoint_compl_right⟩,?_⟩
  rintro ⟨r,s,a,b,d⟩
  exact ⟨⟨r,a,b.up d.le_compl_left⟩⟩

theorem five_parts :
    Rich B ↔ ∃ r s z : B, Wide r ∧ Wide s ∧ z ≠ ⊥ ∧ Disjoint r s ∧
      Disjoint r z ∧ Disjoint s z := by
  constructor
  · rintro ⟨p,q,t⟩
    exact ⟨p.val,q.valᶜ,q.val ⊓ p.valᶜ,p.property.1,q.property.2,
      fun k => t.not_ge (without.mpr k),
      Disjoint.mono t.le le_rfl disjoint_compl_right,
      Disjoint.mono le_rfl inf_le_right disjoint_compl_right,
      Disjoint.mono le_rfl inf_le_left disjoint_compl_left⟩
  rintro ⟨r,s,z,a,b,n,d,g,k⟩
  have c : Wide (r ⊔ z)ᶜ := b.up (le_compl_iff_disjoint_right.mpr
    (disjoint_sup_right.mpr ⟨d.symm,k⟩))
  exact ⟨⟨r,a,b.up d.le_compl_left⟩,⟨_,a.up le_sup_left,c⟩,
    (show r < r ⊔ z from lt_of_le_of_ne le_sup_left (fun e => n <| le_bot_iff.mp
      ((le_inf (le_sup_right.trans e.ge) le_rfl).trans g.eq_bot.le)))⟩

theorem flat (h : ¬Rich B) : p ≤ q ↔ p = q :=
  ⟨fun l => (eq_or_lt_of_le l).resolve_right (fun k => h ⟨_,_,k⟩),Eq.le⟩

theorem opposite (h : ¬Rich B) : Disjoint p.val q.val ↔ p = flip q := by
  rw [core_disjoint,flat h]

theorem pair_region (h : ¬Rich B) (p : Core B) : Small p.val := by
  refine ⟨wide.mpr p.property.1,fun x l => forget_zero.mpr fun a => ?_⟩
  exact h ⟨⟨x,a,p.property.2.up (compl_le_compl l.le)⟩,p,l⟩

theorem four_atoms (h : ¬Rich B) (p : Core B) :
    ∃ a b c d : B, IsAtom a ∧ IsAtom b ∧ IsAtom c ∧ IsAtom d ∧ a ≠ b ∧ c ≠ d ∧
      p.val = a ⊔ b ∧ p.valᶜ = c ⊔ d := by
  obtain ⟨a,b,i,j,n,t⟩ := (pair_region h p).two
  obtain ⟨c,d,k,l,m,s⟩ := (pair_region h (flip p)).two
  exact ⟨a,b,c,d,i,j,k,l,n,m,t,s⟩

#print axioms divisible
#print axioms four_parts
#print axioms five_parts
#print axioms flat
#print axioms opposite
#print axioms pair_region
#print axioms four_atoms

end Profiles

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
