import GaloisForLFunctions.HTGeometry.Distinctions.OpposingExcesses

/-!
# Simultaneous readings and successive readings

The vector of two observations is itself the answer of
one loss exactly when their pointwise union is a loss.
The same condition says that one pass in either order is
enough and introduces no additional alternatives.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Answers

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z r : B} {u v : Loss B} {R T : Setoid B}

namespace Simultaneous

variable {w : Loss B} {S : Set (Loss B)}

theorem Nested.crossed (k : Nested u v) (x y : B) :
    u.may x ⊓ v.may y ≤ u.may x ⊓ v.may x ⊔ u.may y ⊓ v.may y := by
  refine (inf_eq_left.mpr (k x y)).ge.trans ?_
  rw [inf_sup_left]
  exact sup_le_sup (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    (le_inf inf_le_right (inf_le_left.trans inf_le_right))

theorem Nested.additive (k : Nested u v) (x y : B) :
    u.may (x ⊔ y) ⊓ v.may (x ⊔ y) = u.may x ⊓ v.may x ⊔ u.may y ⊓ v.may y := by
  refine le_antisymm ?_ (sup_le (inf_le_inf (u.mono le_sup_left) (v.mono le_sup_left))
    (inf_le_inf (u.mono le_sup_right) (v.mono le_sup_right)))
  rw [alternative,alternative,inf_sup_right,inf_sup_left,inf_sup_left]
  refine sup_le (sup_le le_sup_left (k.crossed x y)) (sup_le ?_ le_sup_right)
  rw [sup_comm]
  exact k.crossed y x

theorem Nested.language (k : Nested u v) : Language (fun x => u.may x ⊓ v.may x) := by
  have l (x) := le_inf (u.above x) (v.above x)
  refine ⟨l,fun _ _ t => inf_le_inf (u.mono t) (v.mono t),?_,?_⟩
  · intro x
    exact le_antisymm (inf_le_inf ((u.keeps_may x).le.mpr inf_le_left)
      ((v.keeps_may x).le.mpr inf_le_right)) (l _)
  intro x e
  change u.may x ⊓ v.may x = x at e
  have m := congrArg compl e
  rw [compl_inf] at m
  change u.may xᶜ ⊓ v.may xᶜ = xᶜ
  rw [← m,k.additive,(u.keeps_may x).neg.eq,(v.keeps_may x).neg.eq,
    inf_eq_left.mpr (v.above _),inf_eq_right.mpr (u.above _)]

def Nested.common (k : Nested u v) : Loss B := ⟨_,k.language⟩

theorem Nested.vector_eq (k : Nested u v) : answers k.common = vector {u,v} :=
  pair.mpr fun _ => rfl

theorem Nested.greatest (k : Nested u v) : IsGLB {u,v} k.common :=
  exact_meet k.vector_eq

theorem raw_criterion : Reciprocal (vector {u,v}) ↔ Nested u v := by
  rw [pair_reciprocal]
  exact ⟨fun ⟨_,t,_⟩ => nested t,fun k =>
    ⟨_,k.vector_eq,fun _ s => faithful (s.trans k.vector_eq.symm)⟩⟩

theorem simultaneous_iff_successive :
    (∃! w, answers w = vector {u,v}) ↔
      ∀ x, u.may (v.may x) = u.may x ⊔ v.may x :=
  pair_reciprocal.symm.trans (raw_criterion.trans composite_iff.symm)

theorem both_or_neither :
    (∃ w : Loss B, ∀ x, w.may x = u.may x ⊓ v.may x) ↔
    (∃ w : Loss B, ∀ x, w.may x = u.may x ⊔ v.may x) := by
  rw [← joint_iff,composite_iff]
  exact ⟨fun ⟨_,k⟩ => nested (pair.mpr k),fun k => ⟨k.common,fun _ => rfl⟩⟩

#print axioms Nested.additive
#print axioms Nested.language
#print axioms Nested.vector_eq
#print axioms Nested.greatest
#print axioms raw_criterion
#print axioms simultaneous_iff_successive
#print axioms both_or_neither

end Simultaneous

end Statements.Answers

end GaloisForLFunctions.HTGeometry.Distinctions
