import GaloisForLFunctions.HTGeometry.Distinctions.ArbitraryObservations

/-!
# Elementary patterns of occupied records

Order all possible nonnegative local supports by inclusion.
A common point in a minimal nonempty pattern forces exactly
one occupied record in every view. Conversely such a pattern
is minimal independently of global realizability.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] {E F : Set (Set I × Set I)}

def SingleRows (H : Set (Set I)) (E : Set (Set I × Set I)) :=
  ∀ A ∈ H, ∃! T, (A,T) ∈ E

def Atomic (C H : Set (Set I)) (E : Set (Set I × Set I)) :=
  E ∈ possible C H ℤ ∧ E.Nonempty ∧
    ∀ F ∈ possible C H ℤ, F.Nonempty → F ⊆ E → E ⊆ F

theorem possible_range (h : E ∈ possible C H ℤ) (k : (A,T) ∈ E) : A ∈ H ∧ T ∈ C := by
  obtain ⟨_,m,_,rfl⟩ := h
  exact ⟨k.1,by_contra fun n => k.2 (m.1 _ k.1 _ n)⟩

theorem possible_match (h : E ∈ possible C H ℤ) (k : (A,T) ∈ E) (b : B ∈ H) :
    ∃ S, (B,S) ∈ E ∧ S ∈ block entry (A ∩ B) T := by
  obtain ⟨_,m,p,rfl⟩ := h
  obtain ⟨S,t,l⟩ := (p _ k.1).partner (m.2 _ k.1 B b) k.2
  exact ⟨S,⟨b,t⟩,l⟩

theorem possible_each (h : E ∈ possible C H ℤ) (u : E.Nonempty) (a : A ∈ H) :
    ∃ T, (A,T) ∈ E := by
  obtain ⟨⟨B,S⟩,t⟩ := u
  obtain ⟨T,g,_⟩ := possible_match h t a
  exact ⟨T,g⟩

theorem SingleRows.atomic (e : SingleRows H E) (h : E ∈ possible C H ℤ) (u : E.Nonempty) :
    Atomic C H E := by
  refine ⟨h,u,?_⟩
  rintro F f n l ⟨A,T⟩ t
  have a := (possible_range h t).1
  obtain ⟨S,p⟩ := possible_each f n a
  have q := (e A a).unique (l p) t
  exact q ▸ p

theorem atomic_below (h : E ∈ possible C H ℤ) (u : E.Nonempty) :
    ∃ F, Atomic C H F ∧ F ⊆ E := by
  let L := {F ∈ possible C H ℤ | F.Nonempty ∧ F ⊆ E}
  obtain ⟨F,⟨a,b,l⟩,m⟩ := L.toFinite.exists_minimal ⟨_,h,u,Set.Subset.rfl⟩
  exact ⟨F,⟨a,b,fun _ c d k => m ⟨c,d,k.trans l⟩ k⟩,l⟩

theorem Atomic.single (h : Atomic C H E) (p : CommonPoint C H E) : SingleRows H E := by
  obtain ⟨S,s,t⟩ := p
  have each (A : Set I) : ∃ T, A ∈ H → (A,T) ∈ E ∧ T ∈ block entry A S := by
    by_cases a : A ∈ H
    · obtain ⟨T,b⟩ := t A a
      exact ⟨T,fun _ => b⟩
    exact ⟨S,fun b => (a b).elim⟩
  choose f q using each
  let z := fun A => pointMass (f A) (1 : ℤ)
  have k : Compatible C H z := by
    have r (A) (a : A ∈ H) := point_agree (1 : ℤ) (q A a).2
    exact ⟨fun _ a => point_supported (possible_range h.1 (q _ a).1).2 _,
      fun _ a _ b => ((r _ a).mono Set.inter_subset_left).symm.trans
        ((r _ b).mono Set.inter_subset_right)⟩
  have v : footprint H z ∈ possible C H ℤ :=
    ⟨z,k,fun _ _ => point_positive _ zero_le_one,rfl⟩
  have eq (A T : Set I) (t : (A,T) ∈ footprint H z) : f A = T :=
    by_contra fun j => t.2 (if_neg j)
  have l : footprint H z ⊆ E := by
    rintro ⟨A,T⟩ m
    exact eq A T m ▸ (q _ m.1).1
  intro A a
  have u : (A,f A) ∈ footprint H z := ⟨a,by
    change pointMass (f A) (1 : ℤ) (f A) ≠ 0
    rw [pointMass,if_pos rfl]; exact one_ne_zero⟩
  exact ⟨f A,(q _ a).1,fun T j => (eq A T (h.2.2 _ v ⟨_,u⟩ l j)).symm⟩

#print axioms possible_match
#print axioms SingleRows.atomic
#print axioms atomic_below
#print axioms Atomic.single

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
