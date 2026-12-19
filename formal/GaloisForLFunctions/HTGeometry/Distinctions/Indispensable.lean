import GaloisForLFunctions.HTGeometry.Distinctions.PopulationTest

/-!
# Indispensability without a designated fact

Keep histories on which erasing any single reading always leaves
its answer uncertain. The union of all such populations has the
same property. Every actual outcome in this largest population
forces the occurrence of every finite pattern of disagreement.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

open Observations
variable {I X : Type*} {F : I → Setoid X} {A : Set I} {o x y : X}
  {P : Set X} {D : Set A}
variable {U V : Set X}

def Branches (F : I → Setoid X) (A : Set I) (U : Set X) :=
  ∀ x ∈ U, ∀ i : A, ∃ y ∈ U, y ∈ block F (A \ {i.val}) x ∧ ¬F i.val x y

def core (F : I → Setoid X) (A : Set I) :=
  {x | ∃ U, Branches F A U ∧ x ∈ U}

theorem greatest (F : I → Setoid X) (A : Set I) :
    IsGreatest {U | Branches F A U} (core F A) := by
  refine ⟨?_,fun U h x u => ⟨U,h,u⟩⟩
  rintro x ⟨U,h,u⟩ i
  obtain ⟨y,v,k,b⟩ := h x u i
  exact ⟨y,⟨U,h,v⟩,k,b⟩

theorem Needs.branches (h : Needs F A P) : Branches F A Set.univ := by
  intro x _ i
  obtain ⟨y,t,v⟩ := h.2 i x
  refine ⟨y,Set.mem_univ _,t,fun q => ?_⟩
  have g := h.1 _ _ (full_of_missing i t q)
  tauto

theorem Branches.realize (b : Branches F A U) (p : o ∈ U) (d : D.Finite) :
    ∃ y ∈ U, pattern F A o y = D := by
  induction D,d using Set.Finite.induction_on with
  | empty => exact ⟨o,p,anchor _ _ _⟩
  | @insert i D a _ ih =>
    obtain ⟨x,v,rfl⟩ := ih
    obtain ⟨y,u,t,k⟩ := b x v i
    have s : F i.val o x := by_contra a
    have r : i ∈ pattern F A o y := fun e => k ((F _).trans ((F _).symm s) e)
    refine ⟨y,u,?_⟩
    rw [insert_toggle a]
    exact ((two_lifts i _ _).mp (same_remaining i t o)).resolve_left fun e => a (e ▸ r)

theorem Branches.onto (b : Branches F A U) (p : o ∈ U) [Finite A] :
    Function.Surjective (fun y : U => pattern F A o y.val) := by
  intro D
  obtain ⟨y,u,e⟩ := b.realize p (Set.toFinite D)
  exact ⟨⟨y,u⟩,e⟩

theorem Branches.finite (b : Branches F A U) (p : o ∈ U) (u : U.Finite) : A.Finite := by
  choose y g t using fun i : A => b.realize p (Set.finite_singleton i)
  haveI : Finite U := u
  refine Set.finite_coe_iff.mp (Finite.of_injective (fun i => (⟨y i,g i⟩ : U)) ?_)
  intro i j e
  have k : ({i} : Set A) = {j} :=
    (t i).symm.trans ((congrArg (pattern F A o) (congrArg Subtype.val e)).trans (t j))
  exact show i ∈ ({j} : Set A) from by rw [← k]; exact rfl

theorem Branches.size (b : Branches F A U) (p : o ∈ U) (u : U.Finite) :
    2 ^ Nat.card A ≤ U.ncard := by
  letI := u.fintype
  letI := (b.finite p u).fintype
  have k := Fintype.card_le_of_surjective _ (b.onto p)
  rw [Fintype.card_set] at k
  rw [Nat.card_eq_fintype_card,← Nat.card_coe_set_eq U,Nat.card_eq_fintype_card]
  exact k

theorem Branches.sharp (b : Branches F A U) (p : o ∈ U) (u : U.Finite) :
    U.ncard = 2 ^ Nat.card A ↔
      Function.Bijective (fun y : U => pattern F A o y.val) := by
  letI := u.fintype
  letI := (b.finite p u).fintype
  rw [Fintype.bijective_iff_surjective_and_card,and_iff_right (b.onto p),
    Fintype.card_set,Nat.card_eq_fintype_card,← Nat.card_coe_set_eq U,Nat.card_eq_fintype_card]

theorem population_iff [Fintype X] [Nonempty X] (n : ∀ i : A, Narrow (F i.val)) :
    (∃ w : X → ℤ, Essential F w A) ↔ Branches F A Set.univ := by
  rw [population_test n]
  refine ⟨fun ⟨_,_,h⟩ => h.branches,fun b => ?_⟩
  obtain ⟨o⟩ := (inferInstance : Nonempty X)
  have f := b.finite (Set.mem_univ o) (Set.toFinite _)
  haveI : Finite A := f
  refine ⟨f,(truth_exists n o).mpr fun D => ?_⟩
  obtain ⟨y,_,g⟩ := b.realize (Set.mem_univ o) (Set.toFinite D)
  exact ⟨y,g⟩

#print axioms greatest
#print axioms Needs.branches
#print axioms Branches.realize
#print axioms Branches.finite
#print axioms Branches.size
#print axioms Branches.sharp
#print axioms population_iff

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
