import GaloisForLFunctions.HTGeometry.Distinctions.DecreasingItems

/-!
# Self-adjoint contractions are the identity

If a region loses an atom, the complement of that atom has
to lose another. Both atoms are in the complement of the
contracted region, forcing that complement to be fixed.
This contradicts incidence with the original region.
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

namespace Changes

variable {X : Type*} {H : Set (Set X)} {P D : Set X} {φ ψ : X → X}

variable {A : Set (Item B)} {σ τ : Item B → Item B}

variable {Y : Type*} {K : Set (Set Y)} {α : Item B → Item C} {β : Item C → Item B}

theorem Dual.other_omission (k : Dual σ σ) (c : Contracts σ)
    (p : IsAtom x) (l : x ≤ i.val) (r : ¬ x ≤ (σ i).val) :
    ∃ y, IsAtom y ∧ x ≠ y := by
  have h : Ample B := ⟨_,i.property⟩
  have n : σ (missing h p) ≠ missing h p := by
    intro e
    apply r
    rw [← missing_member h p,transpose,k,e,transpose,missing_member]
    exact l
  obtain ⟨y,q,b,_⟩ := c.omits k.monotone n
  exact ⟨y,q,fun e => p.1
    (le_bot_iff.mp ((le_inf le_rfl (e.le.trans b)).trans inf_compl_eq_bot.le))⟩

theorem Dual.rigid (k : Dual σ σ) (c : Contracts σ) (i : Item B) : σ i = i := by
  by_contra e
  obtain ⟨x,p,a,b⟩ := c.omits k.monotone e
  obtain ⟨y,q,n⟩ := k.other_omission c p a b
  have v := (atom_test p _).resolve_left b
  have w := c.omitted_elsewhere k.monotone p q n a b
  let j : Item B := ⟨(σ i).valᶜ,(wide.mp (pair_loss p q n).1).up (sup_le v w),
    mt compl_eq_top.mp (σ i).property.1.1⟩
  have f := c.two_fixed k.monotone p q n (i := j) v w
  have s : j.valᶜ = (σ i).val := compl_compl _
  have t := k i j
  rw [f,member,member,s] at t
  exact (lt_irrefl _) (t.mpr (lt_of_le_of_ne (show (σ i).val ≤ i.val from c i) (mt Subtype.ext e)))

theorem Dual.left (k : Dual α β) : Function.LeftInverse β α :=
  k.adjoint.rigid k.contracts

theorem Dual.right (k : Dual α β) : Function.RightInverse β α :=
  k.symm.left

def Dual.equiv (k : Dual α β) : Item B ≃ Item C :=
  ⟨α,β,k.left,k.right⟩

theorem Dual.isomorphism (k : Dual α β) (i j : Item B) : α i ≤ α j ↔ i ≤ j := by
  refine ⟨fun l => ?_,fun l => k.monotone l⟩
  have m := k.symm.monotone l
  rwa [k.left i,k.left j] at m

theorem automatic (m : Preserves (family B) (family C) α) :
    Function.Bijective α := by
  obtain ⟨β,k,_⟩ := dual_iff.mp m
  exact k.equiv.bijective

#print axioms Dual.other_omission
#print axioms Dual.rigid
#print axioms Dual.left
#print axioms Dual.right
#print axioms Dual.isomorphism
#print axioms automatic

end Changes

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
