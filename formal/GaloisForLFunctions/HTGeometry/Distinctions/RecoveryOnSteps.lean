import GaloisForLFunctions.HTGeometry.Distinctions.EndpointsOfAStep

/-!
# Recovery is exactly absence of a common endpoint

An elementary family cannot lose anything in a region without
atoms. A nonempty family fails precisely when every member
loses one fixed atom. No atomicity of the algebra is required.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Elementary

open Loss Records

variable {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C] {x y z : B}

variable {p q r s : Point B} {u v w : Step B} {S T : Set (Step B)}

def Adequate (S : Set (Step B)) := Recovers (Subtype.val '' S)

def Basis (S : Set (Step B)) := Adequate S ∧ ∀ T ⊆ S, Adequate T → S ⊆ T

theorem basis_iff : Basis S ↔ MinimalRecovery (Subtype.val '' S) := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,?_⟩
    intro A b m
    let T := {v : Step B | v.val ∈ A}
    have t : T ⊆ S := by
      intro u a
      obtain ⟨v,l,e⟩ := b a
      exact (show v = u from Subtype.ext e) ▸ l
    have q : Adequate T := m.mono (by
      intro u a
      obtain ⟨v,_,rfl⟩ := b a
      exact ⟨v,a,rfl⟩)
    rintro _ ⟨u,l,rfl⟩
    exact k T t q l
  intro h
  refine ⟨h.1,fun T l b => (Set.image_subset_image_iff Subtype.val_injective).mp ?_⟩
  exact h.2 _ ((Set.image_subset_image_iff Subtype.val_injective).mpr l) b

theorem Adequate.mono (h : Adequate S) (t : S ⊆ T) : Adequate T :=
  Recovers.mono h ((Set.image_subset_image_iff Subtype.val_injective).mpr t)

theorem Adequate.covers (h : Adequate S) (p : Point B) : ∃ u ∈ S, p ∉ endpoints u := by
  obtain ⟨_,⟨u,b,rfl⟩,y,n,l,k⟩ := h p.val p.property.1
  exact ⟨u,b,fun a => a ((p.property.le_iff_eq n).mp l ▸ k)⟩

theorem has_endpoint (u : Step B) : (endpoints u).Nonempty := by
  obtain ⟨p,q,n,rfl⟩ := presentation u
  rw [merge_ends]
  exact ⟨_,.inl rfl⟩

theorem inhabited (t : S.Nonempty) : Nonempty (Point B) := by
  obtain ⟨u,_⟩ := t
  obtain ⟨p,_⟩ := has_endpoint u
  exact ⟨p⟩

theorem by_atoms (a : Nonempty (Point B)) :
    Adequate S ↔ ∀ p : Point B, ∃ u ∈ S, p ∉ endpoints u := by
  refine ⟨Adequate.covers,fun h x n => ?_⟩
  by_cases b : ∃ p : Point B, p.val ≤ x
  · obtain ⟨p,l⟩ := b
    obtain ⟨u,t,k⟩ := h p
    exact ⟨_,⟨u,t,rfl⟩,p.val,p.property.1,l,not_not.mp k⟩
  obtain ⟨u,t,_⟩ := h a.some
  refine ⟨_,⟨u,t,rfl⟩,x,n,le_rfl,?_⟩
  obtain ⟨p,q,m,rfl⟩ := presentation u
  exact (pair_keeps p.property q.property).mpr
    (iff_of_false (fun l => b ⟨p,l⟩) (fun l => b ⟨q,l⟩))

theorem fails (a : Nonempty (Point B)) :
    ¬Adequate S ↔ ∃ p, S ⊆ node (positions B) p := by
  rw [by_atoms a]
  constructor
  · intro t
    obtain ⟨p,h⟩ := not_forall.mp t
    exact ⟨p,fun u k => by_contra fun n => h ⟨u,k,n⟩⟩
  exact fun ⟨p,b⟩ h => by
    obtain ⟨u,k,t⟩ := h p
    exact t (b k)

theorem pair_adequate : Adequate {u,v} ↔ Disjoint (endpoints u) (endpoints v) := by
  have a := inhabited (S := {u,v}) ⟨u,.inl rfl⟩
  rw [by_atoms a,Set.disjoint_left]
  constructor
  · intro h p k l
    obtain ⟨w,m,t⟩ := h p
    rcases m with rfl|rfl
    · exact t k
    exact t l
  intro h p
  by_cases k : p ∈ endpoints u
  · exact ⟨v,.inr rfl,h k⟩
  exact ⟨u,.inl rfl,k⟩

theorem pair_test : Disjoint (endpoints u) (endpoints v) ↔ u.val.Apart v.val := by
  rw [← pair_adequate,Adequate,Set.image_pair,recovery]

theorem pair_basis : Basis {u,v} ↔ Disjoint (endpoints u) (endpoints v) := by
  refine ⟨fun h => pair_adequate.mp h.1,fun d => basis_iff.mpr ?_⟩
  rw [Set.image_pair]
  exact (two_minimal.mpr ⟨u.property.1,v.property.1,pair_test.mp d⟩).2

#print axioms basis_iff
#print axioms Adequate.covers
#print axioms by_atoms
#print axioms fails
#print axioms pair_adequate
#print axioms pair_test
#print axioms pair_basis

end Elementary

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
