import GaloisForLFunctions.HTGeometry.Distinctions.Regrouping

/-!
# Every elementary exchange is a change of brackets

An arbitrary exchange between maximal factorizations preserves
the intersection, union and both differences as nodes of both
hierarchies. Thus it regroups three consecutive pieces with one
common interaction choice.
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

theorem Cross.inter_fits (r : Cross A B) (a : Fits A W) (b : Fits B W) :
    Fits (A ∩ B) W := by
  rcases a with a|a|a
  · exact Or.inl (Set.inter_subset_left.trans a)
  · rcases b with b|b|b
    · exact (r.not_right (b.trans a)).elim
    · exact Or.inr (Or.inl (Set.subset_inter a b))
    exact Fits.of_disjoint (Set.disjoint_of_subset_left Set.inter_subset_right b)
  exact Fits.of_disjoint (Set.disjoint_of_subset_left Set.inter_subset_left a)

theorem Cross.diff_fits (r : Cross A B) (a : Fits A W) (b : Fits B W) :
    Fits (A \ B) W := by
  rcases a with a|a|a
  · exact Or.inl (Set.sdiff_subset.trans a)
  · rcases b with b|b|b
    · exact (r.not_right (b.trans a)).elim
    · exact Fits.of_disjoint (Set.disjoint_of_subset_left b Set.disjoint_sdiff_right).symm
    exact Or.inr (Or.inl (Set.subset_sdiff.mpr ⟨a,b.symm⟩))
  exact Fits.of_disjoint (Set.disjoint_of_subset_left Set.sdiff_subset a)

theorem Cross.union_fits (r : Cross A B) (a : Fits A W) (b : Fits B W) :
    Fits (A ∪ B) W := by
  obtain ⟨i,l,t⟩ := r.2.1
  rcases a with a|a|a
  · rcases (b.chain ⟨i,t,a l⟩) with s|s
    · exact Or.inl (Set.union_subset a s)
    exact Or.inr (Or.inl (s.trans Set.subset_union_right))
  · exact Or.inr (Or.inl (a.trans Set.subset_union_left))
  rcases b with b|b|b
  · exact (Set.disjoint_left.mp a l (b t)).elim
  · exact Or.inr (Or.inl (b.trans Set.subset_union_right))
  exact Fits.of_disjoint (Set.disjoint_left.mpr fun _ m p => m.elim
    (fun x => Set.disjoint_left.mp a x p) (fun y => Set.disjoint_left.mp b y p))

theorem corners (h : Full T H) (x : X ∈ H) (y : Block T Y)
    (m : Cross X Y) (k : ∀ W ∈ H, W ≠ X → Fits Y W) :
    X ∩ Y ∈ H ∧ X \ Y ∈ H ∧ Y \ X ∈ H ∧ X ∪ Y ∈ H := by
  have a := h.block x
  have t {V : Set I} (v : Node T V) (u : Fits V X)
      (w : ∀ W, Fits X W → Fits Y W → Fits V W) : V ∈ H := by
    apply h.2 _ v
    intro W g
    by_cases e : W = X
    · exact e.symm ▸ u
    exact w W (h.fits x g) (k W g e)
  exact ⟨t ⟨m.2.1,a.inter y⟩ (Or.inl Set.inter_subset_left) (fun _ => m.inter_fits),
    t ⟨m.1,a.diff y m.2.2⟩ (Or.inl Set.sdiff_subset) (fun _ => m.diff_fits),
    t ⟨m.2.2,y.diff a m.1⟩ (Fits.of_disjoint Set.disjoint_sdiff_left)
      (fun _ p q => m.symm.diff_fits q p),
    t ⟨(h.node x).1.mono Set.subset_union_left,a.union y m.2.1⟩
      (Or.inr (Or.inl Set.subset_union_left)) (fun _ => m.union_fits)⟩

theorem Turn.geometry (u : Turn T H G) : ∃ X ∈ H, ∃ Y ∈ G, Cross X Y ∧
    H \ {X} = G \ {Y} ∧ X ∩ Y ∈ H ∩ G ∧ X \ Y ∈ H ∩ G ∧
    Y \ X ∈ H ∩ G ∧ X ∪ Y ∈ H ∩ G ∧
    ∀ i ∈ X \ Y, ∀ j ∈ X ∩ Y, ∀ k ∈ Y \ X,
      view T i j = view T i k ∧ view T i k = view T j k := by
  obtain ⟨h,g,X,x,Y,y,n,e⟩ := u
  have c := exchange_cross h g x y n e
  obtain ⟨a,b,p,q⟩ := corners h x (g.block y) c (fun _ v l => g.fits y (e.le ⟨v,l⟩).1)
  obtain ⟨r,s,t,z⟩ := corners g y (h.block x) c.symm (fun _ v l => h.fits x (e.ge ⟨v,l⟩).1)
  rw [Set.inter_comm] at r
  rw [Set.union_comm] at z
  exact ⟨X,x,Y,y,c,e,⟨a,r⟩,⟨b,t⟩,⟨p,s⟩,⟨q,z⟩,fun _ f _ l _ m =>
    common_comparisons (h.block x) (g.block y) f l m⟩

#print axioms Cross.inter_fits
#print axioms Cross.diff_fits
#print axioms Cross.union_fits
#print axioms corners
#print axioms Turn.geometry

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
