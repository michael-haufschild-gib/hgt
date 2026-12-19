import GaloisForLFunctions.HTGeometry.Distinctions.LocalRigidity

/-!
# The unique nonidentity change at a first predicate

Reversibility follows from testing all unary predicates.
At a minimal predicate the identity and one exchange exhaust
the admissible local functions, even on infinite systems.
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

theorem returns (a : Acts t u) : Function.Involutive (perm t) := by
  intro i
  exact Subtype.ext (by rw [← a.on_item,← a.on_item,u.reversal])

theorem pull_row (a : Acts t u) (i : Item B) :
    perm t ⁻¹' row i = row (perm t i) := by
  obtain ⟨b,rfl⟩ := a
  have k : Function.Involutive (perm (assign b.orderIso)) := returns (u := u) ⟨b,rfl⟩
  ext j
  rw [Set.mem_preimage,← translate (extension b.orderIso),k]

theorem local_action (a : Acts t u) (p : IsAtom u) :
    Local (family B) (yes u) (perm t) := by
  constructor
  · intro D g
    rw [← rows] at g
    obtain ⟨i,rfl⟩ := g
    rw [pull_row a]
    exact row_mem _
  intro D g k
  rw [← rows] at g
  obtain ⟨i,rfl⟩ := g
  have m := (constant ⟨_,i.property⟩ p).mp k
  rw [pull_row a,show perm t i = i from Subtype.ext ((a.on_item i).symm.trans (stationary.mpr m))]

theorem swaps (h : Ample B) (a : IsAtom x) (b : IsAtom y) (n : x ≠ y)
    (k : Acts t (forget (x ⊔ y))) :
    perm t (missing h a) = missing h b ∧ perm t (missing h b) = missing h a := by
  have e : perm t (missing h a) = missing h b := by
    apply Subtype.ext
    rw [← k.on_item]
    change (forget (x ⊔ y)).turn xᶜ = yᶜ
    rw [turn_neg,exchange_acts a b n]
  exact ⟨e,by rw [← e,returns k]⟩

theorem local_iff (h : Ample B) (a : IsAtom u) (k : Acts t u) :
    Local (family B) (yes u) σ ↔ σ = id ∨ σ = perm t := by
  refine ⟨fun m => ?_,by rintro (rfl|rfl); exact idle _ _; exact local_action k a⟩
  obtain ⟨x,y,p,q,n,rfl⟩ := Loss.minimal.mp a
  rcases orientations h p q n m with ⟨e,r⟩|⟨e,r⟩
  · exact .inl (fixed_function h p q n m e r)
  have v := swaps h p q n k
  have z := fixed_function h p q n (m.comp (local_action k a))
    (by rw [Function.comp_apply,v.1,r]) (by rw [Function.comp_apply,v.2,e])
  right
  funext i
  have l := congrFun z (perm t i)
  rw [Function.comp_apply,returns k] at l
  exact l

def Change (H : Set (Set X)) (P : Set X) (φ : X → X) :=
  Local H P φ ∧ φ ≠ id

theorem change_iff (h : Ample B) (a : IsAtom u) (k : Acts t u) :
    Change (family B) (yes u) σ ↔ σ = perm t := by
  refine ⟨fun m => ((local_iff h a k).mp m.1).resolve_left m.2,?_⟩
  rintro rfl
  refine ⟨local_action k a,fun e => ?_⟩
  obtain ⟨x,y,p,q,n,rfl⟩ := Loss.minimal.mp a
  exact n ((missing_injective h p q).mp ((congrFun e _).symm.trans (swaps h p q n k).1))

theorem forced_change (p : First (family B) A) :
    ∃! σ, Change (family B) A σ := by
  have h : Ample B := by
    have k := p.1
    rw [← rows] at k
    obtain ⟨i,_⟩ := k
    exact ⟨_,i.property⟩
  obtain ⟨u,a,rfl⟩ := (first_reading h).mp p
  have t := change_iff (σ := perm (stepAssignment ⟨u,a⟩)) h a (step_acts ⟨u,a⟩)
  exact ⟨_,t.mpr rfl,fun _ => (change_iff h a (step_acts ⟨u,a⟩)).mp⟩

theorem automatically_reversible (p : First (family B) A) (m : Local (family B) A σ) :
    Function.Involutive σ := by
  have h : Ample B := by
    have z := p.1
    rw [← rows] at z
    obtain ⟨i,_⟩ := z
    exact ⟨_,i.property⟩
  obtain ⟨u,a,rfl⟩ := (first_reading h).mp p
  rcases (local_iff h a (step_acts ⟨u,a⟩)).mp m with rfl|rfl
  · exact fun _ => rfl
  exact returns (step_acts ⟨u,a⟩)

#print axioms returns
#print axioms pull_row
#print axioms local_action
#print axioms swaps
#print axioms local_iff
#print axioms change_iff
#print axioms forced_change
#print axioms automatically_reversible

end Changes

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
