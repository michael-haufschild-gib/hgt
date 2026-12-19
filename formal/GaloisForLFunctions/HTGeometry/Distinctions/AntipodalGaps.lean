import GaloisForLFunctions.HTGeometry.Distinctions.CubeDistances

/-!
# The minimal geometric obstruction

Two records bound a face on just their differing answers.
Missing shortest paths are witnessed by such a face containing
only its antipodal endpoints at distance at least two. Apply
this inside every space of parallel cubes.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Cubes

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable {U V W o : Set I} {j : I}

def Gap (C : Set (Set I)) (S T : Set I) :=
  S ∈ C ∧ T ∈ C ∧ S ≠ T ∧ (∀ V ∈ C, toggle V S ⊆ toggle T S → V = S ∨ V = T) ∧
    ¬ (toggle T S).Subsingleton

theorem Gap.obstructs (p : Gap C S T) : ¬Greedy C := by
  intro k
  obtain ⟨i,d,t⟩ := k _ p.1 _ p.2.1 p.2.2.1
  have e := (p.2.2.2.1 _ t (by rw [return_diff]; exact Set.singleton_subset_iff.mpr d)).resolve_left
    (changed_bit i S)
  apply p.2.2.2.2
  rw [← e,return_diff]
  exact Set.subsingleton_singleton

theorem difference_subsingleton (n : S ≠ T) (h : (toggle T S).Subsingleton) :
    ∃ i ∈ toggle T S, toggle {i} S = T := by
  obtain ⟨i,d⟩ := differing n
  have e : toggle T S = {i} := Set.Subset.antisymm (fun _ m => h m d)
    (Set.singleton_subset_iff.mpr d)
  exact ⟨i,d,by rw [← e,return_diff]⟩

theorem gap_iff [Finite I] : ¬ Greedy C ↔ ∃ S T, Gap C S T := by
  refine ⟨fun h => ?_,fun ⟨_,_,p⟩ => p.obstructs⟩
  by_contra k
  apply h
  intro S s T t n
  let M := {D | ∃ U ∈ C, S ≠ U ∧ D = toggle U S ∧ D ⊆ toggle T S}
  have r : toggle T S ∈ M := ⟨T,t,n,rfl,Set.Subset.rfl⟩
  obtain ⟨_,⟨U,u,v,rfl,l⟩,m⟩ := (Set.toFinite M).exists_minimal ⟨_,r⟩
  have x (V) (b : V ∈ C) (d : toggle V S ⊆ toggle U S) : V = S ∨ V = U := by
    by_cases g : S = V
    · exact Or.inl g.symm
    have w := m (show toggle V S ∈ M from ⟨V,b,g,rfl,d.trans l⟩) d
    have e := congrArg (fun D => toggle D S) (Set.Subset.antisymm d w)
    exact Or.inr (by simpa only [return_diff] using e)
  have q : (toggle U S).Subsingleton := by_contra fun w => k ⟨_,_,s,u,v,x,w⟩
  obtain ⟨i,a,e⟩ := difference_subsingleton v q
  exact ⟨_,l a,e.symm ▸ u⟩

theorem Gap.outside (g : Gap (rooms C A) S T) : toggle T S ⊆ Aᶜ := by
  intro i d a
  have t : toggle {i} S ∈ rooms C A :=
    anchor g.1 (match_toggle.mpr (by rw [return_diff]; exact Set.singleton_subset_iff.mpr a))
  have e := (g.2.2.2.1 _ t (by rw [return_diff]; exact Set.singleton_subset_iff.mpr d)).resolve_left
    (changed_bit i S)
  apply g.2.2.2.2
  rw [← e,return_diff]
  exact Set.subsingleton_singleton

theorem failure [Finite I] : ¬Independent C ↔ ∃ A S T, Gap (rooms C A) S T := by
  rw [geometry,AllParallel,not_forall]
  exact exists_congr fun _ => gap_iff

theorem rank_test [Finite I] :
    Independent C ↔ ∀ A : Set I, ¬(Aᶜ : Set I).Subsingleton → Isometric (rooms C A) := by
  refine ⟨fun t A _ => parallel_distances.mp t A,fun h => by_contra fun t => ?_⟩
  obtain ⟨A,S,T,g⟩ := failure.mp t
  exact g.obstructs (distance.mpr (h A fun r => g.2.2.2.2
    (fun _ i _ j => r (g.outside i) (g.outside j))))

#print axioms Gap.obstructs
#print axioms difference_subsingleton
#print axioms gap_iff
#print axioms Gap.outside
#print axioms failure
#print axioms rank_test

end Cubes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
