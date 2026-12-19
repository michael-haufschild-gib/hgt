import GaloisForLFunctions.HTGeometry.Distinctions.InducedChanges

/-!
# The entire symmetry group of the order

Each additive bijection of finite changes acts on all experiments.
Every order isomorphism is obtained once in this way, without a
choice of coordinates on either side.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Experiments

open Observations

variable {I J : Type*} {C P Q M N : Set (Set I)} {B : Set (Set J)}
  {S T D E : Set I} {p q : Bit I}

variable (h : Completes C) (a : C.Nonempty) (b : Completes B) (u : B.Nonempty)
  (f : FamilyOrder C ≃o FamilyOrder B)

def transport (e : Change I ≃+ Change J) (m : ↥(Families I)) : ↥(Families J) :=
  ⟨e.symm ⁻¹' m.val,by
    have t := m.property
    refine ⟨?_,fun x i y j => ?_⟩
    · rw [Set.mem_preimage,map_zero]
      exact t.1
    rw [Set.mem_preimage,map_add]
    exact t.2 _ i _ j⟩

def transportOrder (e : Change I ≃+ Change J) : ↥(Families I) ≃o ↥(Families J) where
  toFun := transport e
  invFun := transport e.symm
  left_inv m := Subtype.ext (Set.ext fun x => by
    change e.symm (e x) ∈ m.val ↔ _
    rw [e.symm_apply_apply])
  right_inv m := Subtype.ext (Set.ext fun x => by
    change e (e.symm x) ∈ m.val ↔ _
    rw [e.apply_symm_apply])
  map_rel_iff' := by
    intro m n
    refine ⟨fun k x i => ?_,fun k _ t => k t⟩
    have t : e.symm (e x) ∈ m.val := by rw [e.symm_apply_apply]; exact i
    have g : e.symm (e x) ∈ n.val := k (show e x ∈ (transport e m).val from t)
    rwa [e.symm_apply_apply] at g

def implement (e : Change I ≃+ Change J) : FamilyOrder C ≃o FamilyOrder B :=
  ((changeOrder h a).trans (transportOrder e)).trans (changeOrder b u).symm

theorem implemented (e : Change I ≃+ Change J) : Acts (implement h a b u e) e := by
  intro x d
  have t : changeOrder b u (implement h a b u e x) =
      transport e (changeOrder h a x) :=
    (changeOrder b u).apply_symm_apply _
  have g := Set.ext_iff.mp (congrArg Subtype.val t) (e d)
  change _ ↔ (e.symm (e d)).val ∈ x.val at g
  rw [e.symm_apply_apply] at g
  exact g

include b u in
theorem Acts.determines {g : FamilyOrder C ≃o FamilyOrder B}
    {e : Change I ≃+ Change J} (k : Acts f e) (l : Acts g e) : f = g := by
  apply OrderIso.ext
  funext x
  apply (changeOrder b u).injective
  apply Subtype.ext
  ext y
  obtain ⟨d,rfl⟩ := e.surjective y
  exact (k x d).trans (l x d).symm

theorem implement_induced : implement h a b u (induced h a b u f) = f :=
  Acts.determines b u _ (implemented h a b u _) (action h a b u f)

theorem induced_implement (e : Change I ≃+ Change J) :
    induced h a b u (implement h a b u e) = e :=
  Acts.unique b u _ (action h a b u _) (implemented h a b u e)

def symmetry : (FamilyOrder C ≃o FamilyOrder B) ≃ (Change I ≃+ Change J) where
  toFun := induced h a b u
  invFun := implement h a b u
  left_inv := implement_induced h a b u
  right_inv := induced_implement h a b u

#print axioms transportOrder
#print axioms implemented
#print axioms Acts.determines
#print axioms implement_induced
#print axioms induced_implement
#print axioms symmetry

end Experiments

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
