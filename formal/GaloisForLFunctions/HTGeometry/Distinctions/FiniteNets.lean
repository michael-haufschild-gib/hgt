import GaloisForLFunctions.HTGeometry.Distinctions.ConnectedAnswers

/-!
# Finite sets of centres

Having a finite set of centres whose finite-radius
balls cover the report is itself a common test. Centres
can be required to belong to the report by doubling the
radius.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Samples

open Statements.Tests Statements.Tests.Collections

variable {X Y Z I J W : Type*} {x y : X} {a b c d : Z}
  {i j : I} {F : I → X → Z} {f g : X → Z}

variable {A B : Sample X Z} {U V : Set Z} {S : Set X}
  {T : Sample X Z → Set Z} {L : Set (Sample X Z) → Set (Sample X Z)}


variable {P : Set Z → Prop}
variable {n m : ℕ} {D E : Set Z}

variable {R : Sample X Z → Set Z} {Q : Set Z → Prop}

def FiniteNet (f g : X → Z) (U : Set Z) := ∃ V : Set Z, V.Finite ∧ Reach f g V U

theorem FiniteNet.of_finite (p : U.Finite) : FiniteNet f g U :=
  ⟨U,p,Reach.refl _ _ _⟩

theorem FiniteNet.extend (t : FiniteNet f g U) (p : Reach f g U V) : FiniteNet f g V := by
  obtain ⟨W,k,h⟩ := t
  exact ⟨W,k,h.trans p⟩

theorem net_common (f g : X → Z) : Common f g (FiniteNet f g) :=
  common_iff.mpr fun _ _ m => ⟨fun h => h.extend m.1,fun h => h.extend m.2⟩

theorem ball_source (h : b ∈ ball f g n U) : ∃ a ∈ U, b ∈ ball f g n {a} := by
  induction n generalizing b with
  | zero => exact ⟨b,h,rfl⟩
  | succ n ih =>
    obtain ⟨c,p,q⟩ := h
    obtain ⟨a,u,v⟩ := ih p
    exact ⟨a,u,c,v,q⟩

theorem FiniteNet.within (t : FiniteNet f g U) : ∃ V : Set Z, V.Finite ∧ V ⊆ U ∧ Reach f g V U := by
  obtain ⟨W,p,n,q⟩ := t
  let R := {a ∈ W | ∃ b ∈ U, b ∈ ball f g n {a}}
  have r : R.Finite := p.subset (fun _ k => k.1)
  letI := r.to_subtype
  have h (a : R) : ∃ b ∈ U, b ∈ ball f g n {a.val} := a.property.2
  choose s m k using h
  refine ⟨Set.range s,Set.finite_range _,Set.range_subset_iff.mpr m,n+n,?_⟩
  intro b u
  obtain ⟨a,l,c⟩ := ball_source (q u)
  let z : R := ⟨a,l,b,u,c⟩
  have j : a ∈ ball f g n (Set.range s) :=
    ball_mono f g n (Set.singleton_subset_iff.mpr (Set.mem_range_self z))
      (ball_reverse (k z))
  rw [ball_add]
  exact ball_mono _ _ _ (Set.singleton_subset_iff.mpr j) c

theorem FiniteNet.top (m : FiniteNet f g Set.univ) (U : Set Z) : FiniteNet f g U :=
  m.extend (Reach.of_subset _ _ (Set.subset_univ _))

theorem Determined.requires (d : Determined f g) (n : f x ≠ g x) :
    FiniteNet f g Set.univ := by
  have e : select f g (FiniteNet f g) = report f :=
    d _ _ (net_common f g).dual (available (duo f g) false)
      (fun A m => if_pos (FiniteNet.of_finite (finite_report _ m)))
  by_contra k
  have t := congrFun e (testAt x (Set.univ \ {f x}))
  rw [select,at_item,Set.insert_sdiff_singleton,Set.insert_eq_of_mem (Set.mem_univ _),
    if_neg k,at_item,Set.insert_eq_of_mem
      (show g x ∈ Set.univ \ {f x} from ⟨Set.mem_univ _,n.symm⟩)] at t
  exact (show f x ∈ Set.univ \ {f x} by rw [t]; exact Set.mem_univ _).2 rfl

#print axioms FiniteNet.of_finite
#print axioms FiniteNet.extend
#print axioms net_common
#print axioms ball_source
#print axioms FiniteNet.within
#print axioms FiniteNet.top
#print axioms Determined.requires

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
