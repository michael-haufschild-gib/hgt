import GaloisForLFunctions.HTGeometry.Distinctions.InteractionComponents

/-!
# A four-point obstruction to separating the two interaction types

If both interaction types connect a nontrivial subset,
four of its labels already exhibit this phenomenon. One type
is a path through them, the other the complementary path.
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

def Four (T : Good I) (e : Prop) (a b c d : I) :=
  Color T e a b ∧ Color T e b c ∧ Color T e c d ∧
    Color T (¬ e) a c ∧ Color T (¬ e) a d ∧ Color T (¬ e) b d

def HasFour (T : Good I) (e : Prop) (A : Set I) :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, Four T e a b c d

theorem Color.cancel (p : Color T (¬ ¬ e) i j) : Color T e i j :=
  (show Edge T i j ↔ ¬ ¬ e from p).trans not_not

theorem Four.distinct (h : Four T e a b c d) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨p,q,r,s,t,u⟩ := h
  exact ⟨fun l => q.exclusive (l ▸ s),fun l => r.exclusive (l ▸ t),
    fun l => p.exclusive (l.symm ▸ u.symm),fun l => p.exclusive (l.symm ▸ s),
    fun l => p.exclusive (l.symm ▸ t),fun l => q.exclusive (l.symm ▸ u)⟩

theorem Four.paths (h : Four T e a b c d) :
    Linked T e {a,b,c,d} ∧ Linked T (¬ e) {a,b,c,d} := by
  obtain ⟨p,q,r,s,t,u⟩ := h
  have m : ({c,a,d,b} : Set I) = {a,b,c,d} := by
    ext i
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  constructor
  · exact (((Linked.single _ _ d).add rfl r.symm).add (Or.inl rfl) q.symm).add (Or.inl rfl) p.symm
  rw [← m]
  exact (((Linked.single _ _ b).add rfl u).add (Or.inl rfl) t.symm).add (Or.inl rfl) s

theorem into_last (h : Linked T (¬ e) (insert a A)) (m : a ∉ A) (l : B ⊆ A)
    (n : B.Nonempty) (v : ∀ x ∈ B, ∀ y ∈ A \ B, Color T e x y) :
    ∃ x ∈ B, Color T (¬ e) x a := by
  have p : B ⊂ insert a A :=
    ⟨l.trans (Set.subset_insert _ _),fun b => m (l (b (Or.inl rfl)))⟩
  obtain ⟨i,k,j,⟨u,w⟩,d⟩ := h.outside p n
  rcases u with rfl|t
  · exact ⟨i,k,d⟩
  exact ((v i k j ⟨t,w⟩).exclusive d).elim

theorem four_from_component (t : Linked T (¬ e) (insert a A)) (n : a ∉ A)
    (l : B ⊂ A) (u : b ∈ B) (p : Color T e b a) (g : Linked T (¬ e) B)
    (h : ∀ i ∈ B, ∀ j ∈ A \ B, Color T e i j) : HasFour T e (insert a A) := by
  obtain ⟨x,r,k⟩ := into_last t n l.1 ⟨b,u⟩ h
  obtain ⟨y,d,m⟩ := into_last (B := A \ B) t n Set.sdiff_subset (Set.sdiff_nonempty.mpr l.2)
    (fun i v j w => (h j (by_contra fun z => w.2 ⟨w.1,z⟩) i v).symm)
  let S := {i | Color T e i a}
  obtain ⟨i,⟨s,v⟩,j,⟨q,w⟩,z⟩ := g.cross (S := S) u p r (fun f => Color.exclusive f k)
  exact ⟨a,Or.inl rfl,i,Or.inr (l.1 s),y,Or.inr d.1,j,Or.inr (l.1 q),
    (show Color T e i a from v).symm,h _ s _ d,(h _ q _ d).symm,m.symm,(other (show ¬ Color T e j a from w)).symm,z⟩

theorem four_points (r : Linked T e A) (t : Linked T (¬ e) A) (n : ¬ A.Subsingleton) :
    HasFour T e A := by
  letI := finite_inputs T
  let L := {B | B ⊆ A ∧ Linked T e B ∧ Linked T (¬ e) B ∧ ¬ B.Subsingleton}
  obtain ⟨B,⟨l,u,v,k⟩,z⟩ := (Set.toFinite L).exists_minimal ⟨A,Set.Subset.rfl,r,t,n⟩
  obtain ⟨U,d,g,x,⟨a,b⟩,w,y,h,p⟩ := exists_leaf u k
  have q : Linked T (¬ e) (insert x U) := w ▸ v
  have j : ¬ Linked T (¬ e) U := by
    intro f
    have m := into_last (e := e) (B := U) q b Set.Subset.rfl ⟨y,h⟩ (fun _ _ _ e => (e.2 e.1).elim)
    obtain ⟨i,e,o⟩ := m
    have ne : ¬ U.Subsingleton := fun s => p.exclusive ((s e h) ▸ o)
    exact b (z ⟨d.trans l,g,f,ne⟩ d a)
  obtain ⟨C,c,s,o,w'⟩ := component (¬ e) h T
  have m : C ⊂ U := ⟨c,fun f => j ((Set.Subset.antisymm c f) ▸ o)⟩
  have y' := four_from_component q b m s p o (fun i i' j j' => (w' i i' j j').cancel)
  rw [← w] at y'
  obtain ⟨i,m,j,n,k,o,v,u,e⟩ := y'
  exact ⟨_,l m,_,l n,_,l o,_,l u,e⟩

#print axioms Four.distinct
#print axioms Four.paths
#print axioms into_last
#print axioms four_from_component
#print axioms four_points

end BinaryFactors

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
