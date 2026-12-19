import GaloisForLFunctions.HTGeometry.Distinctions.UniqueRegrouping

/-!
# The factors shared by all complete hierarchies

A strong block is a nonempty admissible group crossed by
no admissible group. These are precisely the unavoidable
groups. Intersecting all sides of cuts that contain a fixed
point produces one such group.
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

def Strong (T : Good I) (A : Set I) := Node T A ∧ ∀ B, Block T B → Fits A B

def fixedBlocks (T : Good I) := {A | Strong T A}

theorem Strong.fits (h : Strong T A) (b : Block T B) : Fits A B := h.2 _ b

theorem Strong.mem (h : Strong T A) (g : Full T H) : A ∈ H :=
  g.2 _ h.1 fun _ b => h.2 _ (g.block b)

theorem Strong.singleton (T : Good I) (i : I) : Strong T {i} := by
  refine ⟨⟨⟨i,rfl⟩,Block.single _ _⟩,fun B _ => ?_⟩
  by_cases t : i ∈ B
  · exact Or.inl (Set.singleton_subset_iff.mpr t)
  exact Fits.of_disjoint (Set.disjoint_left.mpr fun j e => by
    change j = i at e
    exact e.symm ▸ t)

theorem fixed_hierarchy (T : Good I) : Hierarchy T (fixedBlocks T) :=
  ⟨fun _ a => a.1,fun _ a _ b => a.2 _ b.1.2⟩

theorem strong_iff : Strong T A ↔ ∀ H, Full T H → A ∈ H := by
  refine ⟨fun h _ g => h.mem g,fun v => ?_⟩
  obtain ⟨H,h,_⟩ := (fixed_hierarchy T).extend
  refine ⟨h.node (v H h),fun B b => ?_⟩
  by_cases k : B.Nonempty
  · have t : Hierarchy T {B} := by
      constructor
      · rintro _ rfl; exact ⟨k,b⟩
      rintro _ rfl _ rfl
      exact Fits.same _
    obtain ⟨G,g,u⟩ := t.extend
    exact g.fits (v _ g) (u rfl)
  exact Or.inr (Or.inl (fun _ m => (k ⟨_,m⟩).elim))

def inseparable (T : Good I) (i : I) :=
  {j | ∀ A B, Cut T Set.univ A B → i ∈ A → j ∈ A}

theorem inseparable_self (T : Good I) (i : I) : i ∈ inseparable T i :=
  fun _ _ _ m => m

theorem apart_cut (p : j ∉ inseparable T i) :
    ∃ A B, Cut T Set.univ A B ∧ i ∈ A ∧ j ∈ B := by
  by_contra t
  exact p fun A B c u => (c.cover (Set.mem_univ _)).resolve_right fun v => t ⟨A,B,c,u,v⟩

theorem inseparable_cut (m : j ∈ inseparable T i) (n : k ∈ inseparable T i)
    (c : Cut T Set.univ A B) (a : j ∈ A) : k ∈ A := by
  rcases c.cover (Set.mem_univ i) with h|h
  · exact n _ _ c h
  exact (Set.disjoint_left.mp c.disjoint a (m _ _ c.swap h)).elim

theorem inseparable_strong (T : Good I) (i : I) : Strong T (inseparable T i) := by
  refine ⟨⟨⟨i,inseparable_self T i⟩,?_⟩,?_⟩
  · intro j u k v l n
    obtain ⟨A,B,c,a,b⟩ := apart_cut n
    exact c.left.2 _ (u _ _ c a) _ (v _ _ c a) _ (Set.disjoint_right.mp c.disjoint b)
  intro W w
  by_contra t
  obtain ⟨⟨j,u,r⟩,⟨k,v,s⟩,⟨l,p,q⟩⟩ := cross_iff.mpr t
  obtain ⟨A,B,c,a,b⟩ := apart_cut q
  have y : MeetsBoth W A B := ⟨⟨k,s,v _ _ c a⟩,⟨l,p,b⟩⟩
  have e : j ∈ A \ W := ⟨u _ _ c a,r⟩
  have g := c.shift w (Set.subset_univ _) y ⟨_,e⟩
  exact (inseparable_cut u v g e).2 s

theorem proper_inseparable (t : Cut T Set.univ A B) (i : I) : inseparable T i ⊂ Set.univ := by
  refine ⟨Set.subset_univ _,?_⟩
  intro g
  obtain ⟨a,p⟩ := t.left.1
  obtain ⟨b,q⟩ := t.right.1
  exact Set.disjoint_left.mp t.disjoint
    (inseparable_cut (g (Set.mem_univ a)) (g (Set.mem_univ b)) t p) q

#print axioms Strong.singleton
#print axioms fixed_hierarchy
#print axioms strong_iff
#print axioms apart_cut
#print axioms inseparable_strong
#print axioms proper_inseparable

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
