import GaloisForLFunctions.HTGeometry.Distinctions.AlgebraOfBlocks

/-!
# Partial and complete hierarchical factorizations

A candidate factor has a nonempty block of inputs. A hierarchy
is a family of such blocks in which intersecting blocks are
comparable. Maximal hierarchies always exist and are characterized
by an individual insertion test.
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

def Fits (A B : Set I) := A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def Cross (A B : Set I) := (A \ B).Nonempty ∧ (A ∩ B).Nonempty ∧ (B \ A).Nonempty

theorem Fits.symm (t : Fits A B) : Fits B A :=
  t.elim (fun l => Or.inr (Or.inl l)) fun u => u.elim Or.inl (fun d => Or.inr (Or.inr d.symm))

theorem Fits.same (A : Set I) : Fits A A := Or.inl Set.Subset.rfl

theorem Fits.chain (t : Fits A B) (h : (A ∩ B).Nonempty) : A ⊆ B ∨ B ⊆ A :=
  t.imp_right fun k => k.resolve_right (fun d => h.ne_empty (Set.disjoint_iff_inter_eq_empty.mp d))

theorem Fits.of_disjoint (t : Disjoint A B) : Fits A B := Or.inr (Or.inr t)

theorem Cross.symm (t : Cross A B) : Cross B A :=
  ⟨t.2.2,by rw [Set.inter_comm]; exact t.2.1,t.1⟩

theorem cross_iff : Cross A B ↔ ¬ Fits A B := by
  rw [Cross,Set.sdiff_nonempty,Set.sdiff_nonempty,Set.inter_nonempty,← Set.not_disjoint_iff,Fits]
  tauto

theorem Cross.not_left (t : Cross A B) : ¬ A ⊆ B := Set.sdiff_nonempty.mp t.1
theorem Cross.not_right (t : Cross A B) : ¬ B ⊆ A := t.symm.not_left

theorem Cross.le (t : Cross A B) (l : A ⊆ P) (h : Fits B P) : B ⊆ P := by
  have m : (B ∩ P).Nonempty := t.symm.2.1.mono fun _ a => ⟨a.1,l a.2⟩
  exact (h.chain m).resolve_right fun r => t.not_left (l.trans r)

def Node (T : Good I) (A : Set I) := A.Nonempty ∧ Block T A

def Hierarchy (T : Good I) (H : Set (Set I)) :=
  (∀ A ∈ H, Node T A) ∧ ∀ A ∈ H, ∀ B ∈ H, Fits A B

def Full (T : Good I) (H : Set (Set I)) :=
  Hierarchy T H ∧ ∀ A, Node T A → (∀ B ∈ H, Fits A B) → A ∈ H

theorem Hierarchy.add (h : Hierarchy T H) (a : Node T A) (t : ∀ B ∈ H, Fits A B) :
    Hierarchy T (insert A H) := by
  constructor
  · rintro _ (rfl|b)
    · exact a
    exact h.1 _ b
  rintro _ (rfl|m) _ (rfl|n)
  · exact Fits.same _
  · exact t _ n
  · exact (t _ m).symm
  exact h.2 _ m _ n

theorem Hierarchy.extend (h : Hierarchy T H) : ∃ G, Full T G ∧ H ⊆ G := by
  letI := finite_inputs T
  let S := {G | H ⊆ G ∧ Hierarchy T G}
  obtain ⟨G,⟨l,t⟩,k⟩ := (Set.toFinite S).exists_maximal ⟨H,Set.Subset.rfl,h⟩
  refine ⟨G,⟨t,fun A a u => ?_⟩,l⟩
  have e := Set.subset_insert A G
  exact k ⟨l.trans e,t.add a u⟩ e (Or.inl rfl)

namespace Full

theorem node (h : Full T H) (a : A ∈ H) : Node T A := h.1.1 _ a
theorem block (h : Full T H) (a : A ∈ H) : Block T A := (h.node a).2
theorem fits (h : Full T H) (a : A ∈ H) (b : B ∈ H) : Fits A B := h.1.2 _ a _ b

theorem root (h : Full T H) (t : (Set.univ : Set I).Nonempty) : Set.univ ∈ H :=
  h.2 _ ⟨t,Block.whole _⟩ fun _ _ => Or.inr (Or.inl (Set.subset_univ _))

theorem missing (h : Full T H) (a : Node T A) (n : A ∉ H) : ∃ B ∈ H, Cross A B :=
  by_contra fun t => n (h.2 _ a fun _ b => by_contra fun m => t ⟨_,b,cross_iff.mpr m⟩)

theorem maximal (h : Full T H) (g : Hierarchy T G) (l : H ⊆ G) : G ⊆ H :=
  fun _ m => h.2 _ (g.1 _ m) fun _ v => g.2 _ m _ (l v)

end Full

#print axioms Fits.chain
#print axioms cross_iff
#print axioms Cross.le
#print axioms Hierarchy.add
#print axioms Hierarchy.extend
#print axioms Full.missing
#print axioms Full.maximal

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
