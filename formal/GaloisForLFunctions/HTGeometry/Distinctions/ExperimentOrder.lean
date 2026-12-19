import GaloisForLFunctions.HTGeometry.Distinctions.PeriodClasses

/-!
# Which data survive when only least changes are retained?

All families of least changes, ordered by inclusion, give precisely
the opposite order of partitions. For each partition we find the
largest family of seen differences. Its subfamilies with the same
least changes are classified by their invisible subspaces.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Experiments

open Observations

variable {I : Type*} {C P Q K L M : Set (Set I)} {S T D E : Set I}

variable {r s : Setoid I}

def smallCatalog (C : Set (Set I)) := least '' Catalog C

def largest (r : Setoid I) := evenFinite I \ span r

def singleTest (S : Set I) := evenFinite I \ orth S

theorem of_legal (h : Completes C) (a : C.Nonempty) (k : legal K) :
    evenFinite I \ K ∈ Catalog C :=
  (classification h a).mpr ⟨_,k.1,k.2,rfl⟩

theorem least_largest (r : Setoid I) : least (largest r) = edges r := by
  rw [largest,least_eq (span_legal _).1,span_partition]

theorem least_singleTest (S : Set I) : least (singleTest S) = supports (question S) := by
  rw [singleTest,least_eq (orth_legal _).1,orth_partition]
  apply supports_eq.mpr
  exact fun _ _ => Quotient.eq

theorem least_mono (h : Completes C) (a : C.Nonempty) (p : P ∈ Catalog C)
    (q : Q ∈ Catalog C) (l : P ⊆ Q) : least P ⊆ least Q := by
  obtain ⟨K,k,b,rfl⟩ := (classification h a).mp p
  obtain ⟨L,j,c,rfl⟩ := (classification h a).mp q
  rw [least_eq k,least_eq j,edges_le]
  exact partition_mono j k ((unique_kernel b c).mp l)

theorem least_visible (h : Completes C) (a : C.Nonempty) (p : P ∈ Catalog C) :
    (least P).Nonempty ↔ P.Nonempty := by
  refine ⟨fun ⟨_,t⟩ => ⟨_,t.1⟩,?_⟩
  obtain ⟨K,k,_,rfl⟩ := (classification h a).mp p
  rintro ⟨_,g⟩
  obtain ⟨D,w,_⟩ := crosses k g
  rw [least_eq k]
  exact ⟨D,w⟩

theorem full_order (h : Completes C) (a : C.Nonempty) :
    M ∈ smallCatalog C ↔ ∃! r : Setoid I, M = edges r := by
  constructor
  · rintro ⟨T,t,rfl⟩
    obtain ⟨K,k,_,rfl⟩ := (classification h a).mp t
    exact ⟨_,least_eq k,fun _ e => edges_injective (e.symm.trans (least_eq k))⟩
  rintro ⟨r,rfl,_⟩
  exact ⟨_,of_legal h a (span_legal r),least_largest r⟩

theorem fibre (h : Completes C) (a : C.Nonempty) :
    P ∈ Catalog C ∧ least P = edges r ↔
      ∃ K, legal K ∧ span r ⊆ K ∧ (∀ i j, toggle {i} {j} ∈ K → r i j) ∧
        P = evenFinite I \ K := by
  constructor
  · rintro ⟨p,v⟩
    obtain ⟨K,k,l,rfl⟩ := (classification h a).mp p
    have e := edges_injective ((least_eq k).symm.trans v)
    exact ⟨K,⟨k,l⟩,(adjunction ⟨k,l⟩).mpr e.ge,fun i j t =>
      e.le ((partition_iff k i j).mpr t),rfl⟩
  rintro ⟨K,k,l,q,rfl⟩
  refine ⟨of_legal h a k,(least_eq k.1).trans (congrArg edges ?_)⟩
  exact le_antisymm (Setoid.le_def.mpr fun {_ _} t => q _ _ ((partition_iff k.1 _ _).mp t))
    ((adjunction k).mp l)

theorem greatest_response (h : Completes C) (a : C.Nonempty) (r : Setoid I) :
    IsGreatest {P ∈ Catalog C | least P = edges r} (largest r) := by
  refine ⟨⟨of_legal h a (span_legal r),least_largest r⟩,fun _ p => ?_⟩
  obtain ⟨K,k,l,_,rfl⟩ := (fibre h a).mp p
  exact (unique_kernel k.2 (span_legal _).2).mpr l

theorem singleTest_iff {S : Set I} : D ∈ singleTest S ↔
    D ∈ evenFinite I ∧ ¬Even (S ∩ D).ncard :=
  ⟨fun p => ⟨p.1,fun u => p.2 ⟨p.1,u⟩⟩,fun p => ⟨p.1,fun u => p.2 u.2⟩⟩

theorem decomposition (k : legal K) : D ∈ evenFinite I \ K ↔
    ∃ S ∈ annihilator K, D ∈ singleTest S := by
  constructor
  · intro d
    obtain ⟨S,v,n⟩ := finite_separation k.1 k.finite d.1.1 d.2
    exact ⟨S,v,singleTest_iff.mpr ⟨d.1,n⟩⟩
  rintro ⟨_,v,t⟩
  exact ⟨t.1,fun d => (singleTest_iff.mp t).2 (v _ d)⟩

#print axioms least_singleTest
#print axioms least_mono
#print axioms least_visible
#print axioms full_order
#print axioms fibre
#print axioms greatest_response
#print axioms decomposition

end Experiments

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
