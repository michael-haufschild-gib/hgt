import GaloisForLFunctions.HTGeometry.Distinctions.RootedLevels

/-!
# Every component is exactly one rooted hierarchy

An edge determines its initial question. Even without designating
the two sides, this first question determines every later level.
The resulting local observations exhaust the connected component
of that edge.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations.Blocks

open Records Laws

namespace Hierarchy

variable {X : Type*} {W : Set (Setoid X)} {s t : Setoid X} {A : Set X} {L M : ℕ → Setoid X}

/-- The smallest vertex set closed under taking neighbors. -/
def component (W : Set (Setoid X)) (s : Setoid X) :=
  {t : Setoid X | ∀ V : Set (Setoid X), s ∈ V →
    (∀ u ∈ V, ∀ v B, Edge W u v B → v ∈ V) → t ∈ V}

theorem base_mem (W : Set (Setoid X)) (s : Setoid X) : s ∈ component W s :=
  fun _ i _ => i

theorem carry {r : Setoid X} (j : s ∈ component W r) (v : Edge W s t A) :
    t ∈ component W r := fun _ i k => k s (j _ i k) t _ v

theorem Edge.lift {U : Set (Setoid X)} (d : Edge U s t A) (h : U ⊆ W) :
    Edge W s t A := ⟨h d.1,h d.2.1,d.2.2⟩

theorem contained (k : Forest W) {U : Set (Setoid X)} (h : Forest U) (j : U ⊆ W)
    (i : s ∈ U) : component W s ⊆ U := by
  intro r w
  apply w U i
  intro a l b B d
  obtain ⟨z,e,_⟩ := h.neighbor l d.2.2.1
  exact k.1.eq (j e.2.1) d.2.1 e.2.2.2 d.2.2.2 ▸ e.2.1

theorem levels_unique (k : Forest W) (h : Splits L) (g : Splits M)
    (l : tree L ⊆ W) (m : tree M ⊆ W) (j : L 0 = M 0) : L = M := by
  funext n
  induction n with
  | zero => exact j
  | succ n ih =>
    apply Setoid.ext
    intro x y
    have e := k.1.eq (l (vertex_mem L n x)) (m (vertex_mem M n x)) (h.back n x)
      (by rw [ih]; exact g.back n x)
    have v := h.inside ((L n).refl x)
    rw [e,g.inside ((M n).refl x)] at v
    exact Set.ext_iff.mp v.symm y

theorem Splits.connected (h : Splits L) (j : tree L ⊆ W) (s : Setoid X)
    (i : s ∈ tree L) : tree L ⊆ component W s := by
  obtain ⟨n,x,rfl⟩ := i
  have down (m : ℕ) : vertex L 0 x ∈ component W (vertex L m x) := by
    induction m with
    | zero => exact base_mem _ _
    | succ m ih =>
      intro V t k
      exact ih _ (k _ t _ _ (Edge.lift (h.branch m x).rev j)) k
  have a (y : X) : vertex L 0 y ∈ component W (vertex L n x) := by
    by_cases u : L 0 x y
    · exact vertex_eq u ▸ down n
    exact carry (down n) (Edge.lift (h.across u) j)
  rintro _ ⟨m,y,rfl⟩
  induction m with
  | zero => exact a y
  | succ m ih => exact carry ih (Edge.lift (h.branch m y) j)

theorem Splits.component (h : Splits L) (k : Forest W) (j : tree L ⊆ W)
    (i : s ∈ tree L) : Hierarchy.component W s = tree L :=
  Set.Subset.antisymm (contained k h.forest j i) (h.connected j _ i)

theorem Root.component (k : Forest W) (d : Edge W s t A) :
    Hierarchy.component W s = tree (levels k d) := by
  obtain ⟨x,i⟩ := d.2.2.2.nonempty
  exact (splits k d).component k (subset k d) ⟨0,x,left k d _ i⟩

theorem Root.unique (k : Forest W) (d : Edge W s t A) :
    ∃! L : ℕ → Setoid X, Splits L ∧ L 0 = questionOf A ∧ tree L ⊆ W :=
  ⟨_,⟨splits k d,rfl,subset k d⟩,fun _ i =>
    levels_unique k i.1 (splits k d) i.2.2 (subset k d) i.2.1⟩

theorem Root.flip (k : Forest W) (d : Edge W s t A) :
    levels k d.rev = levels k d := by
  refine levels_unique k (splits k d.rev) (splits k d) (subset k d.rev) (subset k d) ?_
  apply Setoid.ext
  intro x y
  rw [zero,zero,asks,asks,Set.mem_compl_iff,Set.mem_compl_iff]
  tauto

/-- All components, without making a simultaneous choice of roots. -/
theorem vertex_component (k : Forest W) (i : s ∈ W) :
    ∃ L, Splits L ∧ component W s = tree L := by
  have l : Nonempty X := by_contra fun n => k.2.1 _ i (fun x => (n ⟨x⟩).elim)
  obtain ⟨x⟩ := l
  obtain ⟨t,d,_⟩ := k.neighbor i (show Has s (cell s x) from ⟨x,rfl⟩)
  exact ⟨_,Root.splits k d,Root.component k d⟩

#print axioms levels_unique
#print axioms Splits.component
#print axioms Root.component
#print axioms Root.unique
#print axioms Root.flip
#print axioms vertex_component

end Hierarchy

end Observations.Blocks

end GaloisForLFunctions.HTGeometry.Distinctions
