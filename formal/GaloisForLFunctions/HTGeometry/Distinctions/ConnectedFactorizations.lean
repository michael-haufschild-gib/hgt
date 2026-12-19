import GaloisForLFunctions.HTGeometry.Distinctions.DisagreeingHierarchies

/-!
# All changes of complete factorization are generated locally

A sequence of single exchanges reaches any target hierarchy.
It can be chosen so that a node of the target, once present,
is never lost. In particular every face of partial factorizations
has a connected graph of maximal extensions.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Synthesis

universe u

variable {I : Type u} {T : Good I} {A B C D E W X Y Z P Q : Set I}
  {i j k l : I} {H G K : Set (Set I)}

variable {L M : Set (Set I)}

/-- Each step retains all the nodes already shared with the target. -/
inductive Path (T : Good I) (G H : Set (Set I)) : Set (Set I) → Prop
  | start : Full T H → Path T G H H
  | step {K L : Set (Set I)} : Path T G H K → Turn T K L → K ∩ G ⊆ L → Path T G H L

theorem Path.full (t : Path T G H K) : Full T K := by
  cases t with
  | start h => exact h
  | step _ q _ => exact q.2.1

theorem Path.keeps (t : Path T G H K) : H ∩ G ⊆ K ∩ G := by
  induction t with
  | start => exact Set.Subset.rfl
  | step _ _ l h => exact h.trans fun _ m => ⟨l m,m.2⟩

theorem Cut.install (t : Cut T P A B) (g : Full T G) (a : A ∈ G) (b : B ∈ G)
    (p : P ∈ K ∩ G) (r : Path T G H K) :
    ∃ L, Path T G H L ∧ K ∩ G ⊆ L ∩ G ∧ A ∈ L ∧ B ∈ L := by
  letI := finite_inputs T
  let S := {J | ∃ L, Path T G H L ∧ K ∩ G ⊆ L ∩ G ∧ barriers L P A B = J}
  have d : S.Nonempty := ⟨_,K,r,Set.Subset.rfl,rfl⟩
  obtain ⟨J,⟨L,u,l,rfl⟩,m⟩ := (Set.toFinite S).exists_minimal d
  have q := (l p).1
  by_cases e : (barriers L P A B).Nonempty
  · obtain ⟨M,v,s,x⟩ := t.advance u.full q e
    have y : L ∩ G ⊆ M := fun _ z =>
      x ⟨z.1,fun f => t.excludes g a b f.2.1 f.2.2 z.2⟩
    have w : L ∩ G ⊆ M ∩ G := fun _ z => ⟨y z,z.2⟩
    exact (s.2 (m ⟨M,u.step v y,l.trans w,rfl⟩ s.1)).elim
  exact ⟨L,u,l,t.no_barrier u.full q e⟩

theorem connected (h : Full T H) (g : Full T G) : Path T G H G := by
  letI := finite_inputs T
  let S := {J | ∃ K, Path T G H K ∧ K ∩ G = J}
  have d : S.Nonempty := ⟨_,H,.start h,rfl⟩
  obtain ⟨J,⟨K,r,rfl⟩,m⟩ := (Set.toFinite S).exists_maximal d
  by_cases e : K = G
  · exact e ▸ r
  obtain ⟨P,p,A,⟨a,n⟩,B,b,t⟩ := target_cut r.full g e
  obtain ⟨L,u,l,v,_⟩ := t.install g a b p r
  exact (n (m ⟨L,u,rfl⟩ l ⟨v,a⟩).1).elim

theorem invariant {Z : Type*} (f : Set (Set I) → Z)
    (v : ∀ H G, Turn T H G → f H = f G) (h : Full T H) (g : Full T G) : f H = f G := by
  have q {K : Set (Set I)} (r : Path T G H K) : f H = f K := by
    induction r with
    | start => rfl
    | step _ t _ e => exact e.trans (v _ _ t)
  exact q (connected h g)

theorem same_size (h : Full T H) (g : Full T G) : H.ncard = G.ncard := by
  letI := finite_inputs T
  apply invariant Set.ncard _ h g
  rintro M N ⟨_,_,X,x,Y,y,_,e⟩
  have a : insert X (M \ {X}) = M := by
    ext i; by_cases k : i = X <;> simp [k,x]
  have b : insert Y (N \ {Y}) = N := by
    ext i; by_cases k : i = Y <;> simp [k,y]
  have l := Set.ncard_insert_of_notMem (s := M \ {X}) (a := X) (fun t => t.2 rfl)
  have r := Set.ncard_insert_of_notMem (s := N \ {Y}) (a := Y) (fun t => t.2 rfl)
  rw [a,e] at l
  rw [b] at r
  exact l.trans r.symm

#print axioms Path.keeps
#print axioms Cut.install
#print axioms connected
#print axioms invariant
#print axioms same_size

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
