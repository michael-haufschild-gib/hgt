import GaloisForLFunctions.HTGeometry.Distinctions.OrderedSplit

/-!
# Exactly the laws made from two inputs at a time

Recursive ordered joins, with either choice of interaction at
each join, are characterized by the absence of two patterns.
One involves an ordered triple. The other is the ordinary
four-vertex path in the graph, in any order.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Synthesis

universe u

namespace BinaryFactors

variable {I : Type u} {T : Good I} {A B C D E W X Y Z P Q : Set I}
  {i j k l : I} {H G K : Set (Set I)}
variable {e r : Prop} {a b c d : I}

inductive BinaryMade (T : Good I) : Set I → Prop
  | atom {A : Set I} : A.Subsingleton → BinaryMade T A
  | join {A B P : Set I} {e : Prop} :
      Split T P A B e → BinaryMade T A → BinaryMade T B → BinaryMade T P

namespace Split

theorem cover (s : Split T P A B e) (m : i ∈ P) : i ∈ A ∨ i ∈ B := s.union.ge m

theorem lt (s : Split T P A B e) : A ⊂ P ∧ B ⊂ P := by
  obtain ⟨i,p⟩ := s.left
  obtain ⟨j,q⟩ := s.right
  exact ⟨⟨Set.subset_union_left.trans s.union.le,fun t =>
    Set.disjoint_right.mp s.disjoint q (t (s.union.le (Or.inr q)))⟩,
    ⟨Set.subset_union_right.trans s.union.le,fun t =>
    Set.disjoint_left.mp s.disjoint p (t (s.union.le (Or.inl p)))⟩⟩

theorem three_inside (s : Split T P A B e) (x : a ∈ P) (y : b ∈ P) (z : c ∈ P)
    (t : Three T r a b c) : (a ∈ A ∧ b ∈ A ∧ c ∈ A) ∨ (a ∈ B ∧ b ∈ B ∧ c ∈ B) := by
  obtain ⟨p,q,u,v,w⟩ := t
  rcases s.cover y with m|m
  · have g := (s.cover x).resolve_right fun h => precedes_asymm p (s.before _ m _ h)
    refine Or.inl ⟨g,m,(s.cover z).resolve_right fun l => ?_⟩
    have h : Edge T a c ↔ Edge T b c := (s.same _ g _ l).trans (Iff.symm (s.same _ m _ l))
    exact w.exclusive (h.trans v)
  have g := (s.cover z).resolve_left fun h => precedes_asymm q (s.before _ h _ m)
  refine Or.inr ⟨(s.cover x).resolve_left (fun l => ?_),m,g⟩
  have h : Edge T a c ↔ Edge T a b := (s.same _ l _ g).trans (Iff.symm (s.same _ l _ m))
  exact w.exclusive (h.trans u)

theorem through (s : Split T P A B e) (l : W ⊆ P) (q : Linked T r W)
    (m : MeetsBoth W A B) : e ↔ r := by
  obtain ⟨⟨i,x,g⟩,⟨j,y,h⟩⟩ := m
  obtain ⟨a,v,b,u,t⟩ := q.cross x g y (Set.disjoint_right.mp s.disjoint h)
  have n := (s.cover (l u.1)).resolve_left u.2
  exact (Iff.symm (s.same _ v.2 _ n)).trans t

theorem path_inside (s : Split T P A B e) (l : W ⊆ P)
    (p : Linked T r W) (q : Linked T (¬ r) W) : W ⊆ A ∨ W ⊆ B := by
  by_cases k : W ⊆ A
  · exact Or.inl k
  obtain ⟨x,u,v⟩ := Set.not_subset.mp k
  refine Or.inr fun i m => (s.cover (l m)).resolve_left fun j => ?_
  have h : MeetsBoth W A B := ⟨⟨i,m,j⟩,⟨x,u,(s.cover (l u)).resolve_left v⟩⟩
  have t := (s.through l p h).symm.trans (s.through l q h)
  tauto

theorem clear (s : Split T P A B e) (u : Clear T A) (v : Clear T B) : Clear T P := by
  intro r
  constructor
  · rintro ⟨a,x,b,y,c,z,t⟩
    rcases s.three_inside x y z t with ⟨l,m,n⟩|⟨l,m,n⟩
    · exact (u r).1 ⟨_,l,_,m,_,n,t⟩
    exact (v r).1 ⟨_,l,_,m,_,n,t⟩
  rintro ⟨a,x,b,y,c,z,d,w,t⟩
  have k (Q : Set I) : ({a,b,c,d} : Set I) ⊆ Q ↔ a ∈ Q ∧ b ∈ Q ∧ c ∈ Q ∧ d ∈ Q := by
    rw [Set.insert_subset_iff,Set.insert_subset_iff,Set.pair_subset_iff]
  rcases s.path_inside ((k P).mpr ⟨x,y,z,w⟩) t.paths.1 t.paths.2 with g|g
  · obtain ⟨l,m,n,h⟩ := (k _).mp g
    exact (u r).2 ⟨_,l,_,m,_,n,_,h,t⟩
  obtain ⟨l,m,n,h⟩ := (k _).mp g
  exact (v r).2 ⟨_,l,_,m,_,n,_,h,t⟩

end Split

theorem BinaryMade.clear (t : BinaryMade T A) : Clear T A := by
  induction t with
  | atom h =>
    intro r
    exact ⟨fun ⟨_,x,_,y,_,_,v⟩ => precedes_ne v.1 (h x y),
      fun ⟨_,x,_,y,_,_,_,_,v⟩ => v.distinct.1 (h x y)⟩
  | join s _ _ a b => exact s.clear a b

theorem Clear.binary (t : Clear T A) : BinaryMade T A := by
  letI := finite_inputs T
  by_contra n
  let L := {B | B ⊆ A ∧ ¬ BinaryMade T B}
  obtain ⟨P,⟨l,u⟩,k⟩ := (Set.toFinite L).exists_minimal ⟨A,Set.Subset.rfl,n⟩
  have h {B} (m : B ⊂ P) : BinaryMade T B :=
    by_contra fun e => m.2 (k ⟨m.1.trans l,e⟩ m.1)
  obtain ⟨B,C,r,s⟩ := (t.down l).split (fun m => u (.atom m))
  exact u (.join s (h s.lt.1) (h s.lt.2))

theorem obstructions : BinaryMade T A ↔ Clear T A := ⟨BinaryMade.clear,Clear.binary⟩

theorem BinaryMade.down (t : BinaryMade T A) (l : B ⊆ A) : BinaryMade T B :=
  (t.clear.down l).binary

theorem local_test : BinaryMade T A ↔ ∀ B ⊆ A, B.ncard ≤ 4 → BinaryMade T B := by
  refine ⟨fun t _ l _ => t.down l,fun t => Clear.binary ?_⟩
  intro r
  have s (b c d : I) : ({b,c,d} : Set I).ncard ≤ 3 := by
    have m := Set.ncard_insert_le b {c,d}
    have h := Set.ncard_insert_le c {d}
    rw [Set.ncard_singleton] at h
    omega
  constructor
  · rintro ⟨a,x,b,y,c,z,k⟩
    have l : ({a,b,c} : Set I) ⊆ A := Set.insert_subset_iff.mpr ⟨x,Set.pair_subset_iff.mpr ⟨y,z⟩⟩
    exact ((t _ l ((s _ _ _).trans (by decide))).clear r).1
      ⟨a,Or.inl rfl,b,Or.inr (Or.inl rfl),c,Or.inr (Or.inr rfl),k⟩
  rintro ⟨a,x,b,y,c,z,d,w,k⟩
  have l : ({a,b,c,d} : Set I) ⊆ A :=
    Set.insert_subset_iff.mpr ⟨x,Set.insert_subset_iff.mpr ⟨y,Set.pair_subset_iff.mpr ⟨z,w⟩⟩⟩
  have h : ({a,b,c,d} : Set I).ncard ≤ 4 :=
    (Set.ncard_insert_le a _).trans (Nat.succ_le_succ (s b c d))
  exact ((t _ l h).clear r).2 ⟨a,Or.inl rfl,b,Or.inr (Or.inl rfl),
    c,Or.inr (Or.inr (Or.inl rfl)),d,Or.inr (Or.inr (Or.inr rfl)),k⟩

#print axioms Split.three_inside
#print axioms Split.path_inside
#print axioms Split.clear
#print axioms BinaryMade.clear
#print axioms Clear.binary
#print axioms obstructions
#print axioms BinaryMade.down
#print axioms local_test

end BinaryFactors

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
