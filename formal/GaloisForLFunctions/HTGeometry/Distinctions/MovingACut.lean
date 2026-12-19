import GaloisForLFunctions.HTGeometry.Distinctions.EveryRegrouping

/-!
# Uncovering a chosen cut by elementary exchanges

Count the proper subexpressions which meet both sides of
a desired cut. A smallest such expression can be rotated into
one side using its sibling. No expression confined to a side
is lost and no new expression straddles the cut.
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

def barriers (H : Set (Set I)) (P A B : Set I) :=
  {X ∈ H | X ⊂ P ∧ MeetsBoth X A B}

theorem barriers_symm (H : Set (Set I)) (P A B : Set I) :
    barriers H P B A = barriers H P A B :=
  Set.ext fun _ => ⟨fun t => ⟨t.1,t.2.1,t.2.2.symm⟩,fun t => ⟨t.1,t.2.1,t.2.2.symm⟩⟩

theorem Cut.no_barrier (t : Cut T P A B) (h : Full T H) (p : P ∈ H)
    (e : ¬ (barriers H P A B).Nonempty) : A ∈ H ∧ B ∈ H :=
  t.included h p fun _ u l => t.side l.1 fun m => e ⟨_,u,l,m⟩

theorem Cut.move_out (t : Cut T P A B) (h : Full T H) (u : X ∈ barriers H P A B)
    (m : X ∩ A ∈ H) (n : X ∩ B ∈ H) (y : Y ∈ H) (d : D ∈ H)
    (l : Cut T Y X D) (a : D ⊆ A) :
    ∃ G, Turn T H G ∧ barriers G P A B ⊂ barriers H P A B ∧ H \ barriers H P A B ⊆ G := by
  let Z := X ∩ A ∪ D
  have z : Z = Y ∩ A := by
    exact Set.ext fun _ => ⟨fun e =>
      e.elim (fun v => ⟨l.le v.1,v.2⟩) (fun v => ⟨l.swap.le v,a v⟩),
      fun e => (l.cover e.1).imp_left fun v => ⟨v,e.2⟩⟩
  have k : Block T Z := by rw [z]; exact (h.block y).inter t.left.2
  have r := t.restrict (h.block u.1) u.2.1.1 u.2.2
  have step := l.turn r h y u.1 d m n k
  change Turn T H (rotate H X Z) at step
  have q : ¬ MeetsBoth Z A B := by
    rintro ⟨_,i,p,b⟩
    exact Set.disjoint_left.mp t.disjoint (z.le p).2 b
  refine ⟨_,step,⟨?_,?_⟩,?_⟩
  · intro W w
    have v : W ∈ H \ {X} := w.1.resolve_left (fun e => q (e ▸ w.2.2))
    exact ⟨v.1,w.2⟩
  · intro s
    have v : X ∈ rotate H X Z := (s u).1
    exact v.elim (fun e => q (e ▸ u.2.2)) (fun l => l.2 rfl)
  exact fun _ g => Or.inr ⟨g.1,fun e => g.2 ((show _ = X from e).symm ▸ u)⟩

theorem Cut.advance (t : Cut T P A B) (h : Full T H) (p : P ∈ H)
    (s : (barriers H P A B).Nonempty) :
    ∃ G, Turn T H G ∧ barriers G P A B ⊂ barriers H P A B ∧ H \ barriers H P A B ⊆ G := by
  letI := finite_inputs T
  obtain ⟨X,u,k⟩ := (Set.toFinite _).exists_minimal s
  have x := u.1
  have l := u.2.1
  have m := u.2.2
  have a := t.restrict (h.block x) l.1 m
  have b := a.included h x fun W v q => by
    have d : W ⊂ P := ⟨q.1.trans l.1,fun y => l.2 (y.trans q.1)⟩
    have n : ¬ MeetsBoth W A B := fun f => q.2 (k ⟨v,d,f⟩ q.1)
    exact (t.side d.1 n).imp (fun c => Set.subset_inter q.1 c)
      (fun c => Set.subset_inter q.1 c)
  obtain ⟨Y,y,w,r⟩ := h.parent x p l
  have f := (t.restrict (h.block y) w (m.up r.2.1.1)).complement h y r
  have g : ¬ MeetsBoth (Y \ X) A B :=
    no_grid t.left.2 t.right.2 t.disjoint (h.block x) f.2.right.2 f.2.disjoint m
  rcases t.side (Set.sdiff_subset.trans w) g with c|c
  · exact t.move_out h u b.1 b.2 y f.1 f.2 c
  have v : X ∈ barriers H P B A := ⟨x,l,m.symm⟩
  simpa only [barriers_symm _ P B A] using t.swap.move_out h v b.2 b.1 y f.1 f.2 c

#print axioms Cut.no_barrier
#print axioms Cut.move_out
#print axioms Cut.advance

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
