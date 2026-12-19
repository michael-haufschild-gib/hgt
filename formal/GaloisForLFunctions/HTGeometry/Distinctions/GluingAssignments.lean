import GaloisForLFunctions.HTGeometry.Distinctions.BinaryUnion

/-!
# Least symmetric extensions

For symmetric assignments, agreement on all common marks
is necessary and sufficient for a common extension. That
extension always has a unique least choice.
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

variable {s₁ s₂ : Item B ≃ family B}

def Extending {X : Type*} {H : Set (Set X)} (p q w : X ≃ H) :=
  Symmetric w ∧ ExtendsMarks p w ∧ ExtendsMarks q w

def Glue {X : Type*} {H : Set (Set X)} (p q w : X ≃ H) :=
  Extending p q w ∧ ∀ r, Extending p q r → ExtendsMarks w r

theorem marks_trans (a : ExtendsMarks t t') (b : ExtendsMarks t' s₁) :
    ExtendsMarks t s₁ := fun i r => (a i r).trans (b i (a.inclusion r))

theorem marks_antisymm (h : Ample B) (a : Symmetric t) (b : Symmetric t')
    (k : ExtendsMarks t t') (r : ExtendsMarks t' t) : t = t' := by
  obtain ⟨u,p,_⟩ := (observation h).mp a
  obtain ⟨v,q,_⟩ := (observation h).mp b
  have e := le_antisymm ((order_from_marks h p q).mp k) ((order_from_marks h q p).mp r)
  subst v
  exact p.unique_assignment q

theorem necessary (k : Extending t t' s₁) : Agree t t' :=
  fun i a b => (k.2.1 i a).trans (k.2.2 i b).symm

theorem Glue.unique (h : Ample B) (k : Glue t t' s₁) (r : Glue t t' s₂) : s₁ = s₂ :=
  marks_antisymm h k.1.1 r.1.1 (k.2 _ r.1) (r.2 _ k.1)

theorem construction (h : Ample B) (p : Acts t u) (q : Acts t' v)
    (a : u.Binary) (b : v.Binary) (m : Cross u v) :
    Glue t t' (assign (m.binary a b).orderIso) := by
  have k : Acts (assign (m.binary a b).orderIso) m.permutes.joint := ⟨m.binary a b,rfl⟩
  have t₀ := m.permutes.least.mp (show m.permutes.joint ≤ m.permutes.joint from le_rfl)
  refine ⟨⟨k.symmetric,(order_from_marks h p k).mpr t₀.1,
    (order_from_marks h q k).mpr t₀.2⟩,?_⟩
  rintro s ⟨e,r,g⟩
  obtain ⟨w,l,_⟩ := (observation h).mp e
  exact (order_from_marks h k l).mpr (m.permutes.least.mpr
    ⟨(order_from_marks h p l).mp r,(order_from_marks h q l).mp g⟩)

theorem gluing (h : Ample B) (a : Symmetric t) (b : Symmetric t') :
    Agree t t' ↔ ∃! s, Glue t t' s := by
  refine ⟨fun r => ?_,fun ⟨_,m,_⟩ => necessary m.1⟩
  obtain ⟨u,p,_⟩ := (observation h).mp a
  obtain ⟨v,q,_⟩ := (observation h).mp b
  have m := ((agreement h p q).mp r).cross p.choose q.choose
  have g := construction h p q p.choose q.choose m
  exact ⟨_,g,fun _ t => t.unique h g⟩

theorem joint_possible (h : Ample B) (a : Symmetric t) (b : Symmetric t') :
    (∃ s, Extending t t' s) ↔ Agree t t' := by
  refine ⟨fun ⟨_,m⟩ => necessary m,fun r => ?_⟩
  obtain ⟨_,k,_⟩ := (gluing h a b).mp r
  exact ⟨_,k.1⟩

#print axioms marks_antisymm
#print axioms necessary
#print axioms Glue.unique
#print axioms construction
#print axioms gluing
#print axioms joint_possible

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
