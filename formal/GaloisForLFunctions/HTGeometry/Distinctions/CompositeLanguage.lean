import GaloisForLFunctions.HTGeometry.Distinctions.LanguageRecovery

/-!
# When the composite is itself a language

If two strongest-consequence operations have a composite of
the same kind it is their least common coarsening. Adjunction
forces the reverse composite to agree. Under joint recovery the
common coarsening is the pointwise union.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

theorem common_keeps : u.may (v.may x) = x ↔ u.Keeps x ∧ v.Keeps x := by
  constructor
  · intro h
    exact ⟨fixed.mpr ((u.mono (v.above _)).trans h.le),
      fixed.mpr ((u.above _).trans h.le)⟩
  rintro ⟨a,b⟩
  rw [b.eq,a.eq]

theorem Permutes.language (h : Permutes u v) : Language (u.may ∘ v.may) := by
  refine ⟨fun x => (v.above _).trans (u.above _),u.mono.comp v.mono,?_,?_⟩
  · intro x
    simp only [Function.comp_apply,← h (v.may x),twice]
  intro x k
  obtain ⟨a,b⟩ := common_keeps.mp k
  exact common_keeps.mpr ⟨a.neg,b.neg⟩

theorem composite : Language (u.may ∘ v.may) ↔ Permutes u v := by
  refine ⟨fun h x => ?_,Permutes.language⟩
  let w : Loss B := ⟨_,h⟩
  have e (y : B) : u.may (v.may x) ≤ y ↔ v.may (u.may x) ≤ y := by
    change w.may x ≤ y ↔ _
    rw [w.adjoint,v.adjoint,u.adjoint,must,must,must,compl_compl]
    rfl
  exact le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)

def Permutes.joint (h : Permutes u v) : Loss B := ⟨_,h.language⟩

theorem Permutes.retained (h : Permutes u v) :
    h.joint.Keeps x ↔ u.Keeps x ∧ v.Keeps x := common_keeps

theorem Permutes.least (h : Permutes u v) :
    h.joint ≤ w ↔ u ≤ w ∧ v ≤ w := by
  simp only [weaker,h.retained,forall_and]

theorem Apart.composite (h : Apart u v) (x : B) :
    u.may (v.may x) = u.may x ⊔ v.may x := by
  refine le_antisymm ?_ (sup_le (u.mono (v.above _)) (u.above _))
  rw [v.range x,alternative,(h.symm.keeps (y := x) le_rfl).eq]
  exact sup_le_sup_left le_sup_right _

theorem Apart.uncertainty (h : Apart u v) :
    ∀ x, (Permutes.joint (u := u) (v := v) h.mixed.swap).doubt x =
      u.doubt x ⊔ v.doubt x := by
  intro x
  let t := Permutes.joint (u := u) (v := v) h.mixed.swap
  have l : u ≤ t ∧ v ≤ t := (Permutes.least (u := u) (v := v) h.mixed.swap).mp le_rfl
  refine le_antisymm ?_ (sup_le (doubt_mono l.1 _) (doubt_mono l.2 _))
  change u.may (v.may x) ⊓ u.may (v.may xᶜ) ≤ _
  rw [h.composite,h.composite,range u x,range v x,range u xᶜ,range v xᶜ,
    doubt_neg,doubt_neg]
  have k (y a b : B) : y ⊔ a ⊔ (y ⊔ b) = y ⊔ (a ⊔ b) := by
    rw [sup_sup_sup_comm,sup_idem]
  rw [k,k,← sup_inf_right,inf_compl_eq_bot,bot_sup_eq]

end Loss

#print axioms Loss.common_keeps
#print axioms Loss.composite
#print axioms Loss.Permutes.retained
#print axioms Loss.Permutes.least
#print axioms Loss.Apart.composite
#print axioms Loss.Apart.uncertainty

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
