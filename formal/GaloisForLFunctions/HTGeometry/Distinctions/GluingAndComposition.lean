import GaloisForLFunctions.HTGeometry.Distinctions.GluingAssignments
import GaloisForLFunctions.HTGeometry.Distinctions.ForcedLocalMotion

/-!
# When successive evaluation is the glued extension

A common marked entry would be reversed twice by the
composite and hence disappear. Disjoint domains are exactly
where succession and least common extension coincide.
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

variable {j₁ j₂ : Item B ≃ family B}

def Successive (t t' s : Item B ≃ family B) := ∀ i, perm s i = perm t (perm t' i)

theorem perm_entry (i : Item B) (e : t i = t' i) : perm t i = perm t' i :=
  congrArg (matching B).symm e

theorem no_overlap (m : Symmetric t) (a : Extending t t' j₁) (c : Successive t t' j₁) :
    Disjoint (diagonal t) (diagonal t') := by
  rw [Set.disjoint_left]
  intro i p q
  have h : Ample B := ⟨_,i.property⟩
  obtain ⟨u,k,_⟩ := (observation h).mp m
  have e := c i
  rw [← perm_entry i (necessary a i p q),Changes.returns k,
    ← perm_entry i (a.2.1 i p)] at e
  apply no_diagonal i
  have f := assignment t i
  rw [e] at f
  rw [f]
  exact p

theorem combined (h : Ample B) (a : Symmetric t) (b : Symmetric t')
    (d : Disjoint (diagonal t) (diagonal t')) :
    ∃ s, Glue t t' s ∧ Successive t t' s ∧ Successive t' t s := by
  obtain ⟨u,p,_⟩ := (observation h).mp a
  obtain ⟨v,q,_⟩ := (observation h).mp b
  have r := (pair h p q).mp d
  have j : Agree t t' := fun _ g l => (Set.disjoint_left.mp d g l).elim
  have k := ((agreement h p q).mp j).cross p.choose q.choose
  have g := construction h p q p.choose q.choose k
  have z : Acts (assign (k.binary p.choose q.choose).orderIso) r.combine :=
    ⟨k.binary p.choose q.choose,rfl⟩
  refine ⟨_,g,fun i => Subtype.ext ?_,fun i => Subtype.ext ?_⟩
  · rw [← z.on_item,r.composition,Function.comp_apply,q.on_item,p.on_item]
  rw [← z.on_item,r.composition,Function.comp_apply,r.commutes,p.on_item,q.on_item]

theorem compatible_extension (h : Ample B) (a : Symmetric t) (b : Symmetric t') :
    Disjoint (diagonal t) (diagonal t') ↔
      ∃ s, Extending t t' s ∧ Successive t t' s := by
  refine ⟨fun d => ?_,fun ⟨_,t,c⟩ => no_overlap a t c⟩
  obtain ⟨s,p,q,_⟩ := combined h a b d
  exact ⟨_,p.1,q⟩

theorem glued_motion (h : Ample B) (a : Symmetric t) (b : Symmetric t')
    (p : Glue t t' j₁) :
    Successive t t' j₁ ↔ Disjoint (diagonal t) (diagonal t') := by
  refine ⟨no_overlap a p.1,fun d => ?_⟩
  obtain ⟨s,l,k,_⟩ := combined h a b d
  exact (l.unique h p) ▸ k

#print axioms no_overlap
#print axioms combined
#print axioms compatible_extension
#print axioms glued_motion

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
