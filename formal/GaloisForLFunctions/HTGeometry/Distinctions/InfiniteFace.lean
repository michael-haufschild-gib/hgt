import GaloisForLFunctions.HTGeometry.Distinctions.FiniteWindows

/-!
# Why an infinite face matters

A free marker outside any finite inspection lets all finite
patterns have a common exterior. Forcing every marker to be
absent exposes two perfectly correlated answers. Even a dense
independent family need not have commuting tests.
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

variable {E F L M N P Q : Set I}

def marked (i j : I) : Set (Set I) :=
  {S | S.Finite ∧ (S ⊆ {i,j} → S = ∅ ∨ S = {i,j})}

theorem marked_finite (p : A ∈ shattered (marked i j)) : A.Finite := by
  obtain ⟨T,t,e⟩ := p Set.univ
  exact t.1.subset fun _ a => (match_iff.mp e _ a).mpr (Set.mem_univ _)

theorem marked_cubes [Infinite I] (i j : I) (d : A.Finite) :
    A ∈ fixedOutside (marked i j) := by
  obtain ⟨k,h⟩ := (d.union ((Set.finite_singleton j).insert i)).exists_notMem
  refine ⟨{k},fun T t => ⟨(d.insert k).subset ?_,?_⟩⟩
  · intro l m
    by_cases a : l ∈ A
    · exact .inr a
    exact .inl ((match_iff.mp t _ a).mp m)
  exact fun g => (h (.inr (g ((match_iff.mp t k (fun l => h (.inl l))).mpr rfl)))).elim

theorem marked_independent [Infinite I] (i j : I) : Independent (marked i j) :=
  fun _ p => marked_cubes _ _ (marked_finite p)

theorem dense_marked [Infinite I] (i j : I) : completion (marked i j) = Set.univ := by
  exact Set.eq_univ_of_forall fun S _ d => fixed_shatters (marked_cubes i j d) S

theorem no_markers (i j : I) :
    face (marked i j) ({i,j} : Set I)ᶜ ∅ = {∅,{i,j}} := by
  apply Set.Subset.antisymm
  · rintro S ⟨s,k⟩
    exact s.2 (fun l t => by_contra fun n => (match_iff.mp k _ n).mp t)
  rintro _ (rfl|rfl)
  · exact ⟨⟨Set.finite_empty,fun _ => .inl rfl⟩,fun _ _ => (entry _).refl _⟩
  exact ⟨⟨(Set.finite_singleton _).insert _,fun _ => .inr rfl⟩,
    match_iff.mpr fun _ a => iff_of_false a (fun s => s.elim)⟩

theorem marked_failure (n : i ≠ j) : ¬ Commuting (marked i j) := by
  intro p
  have h := witness_orders.mp p ({i,j} : Set I)ᶜ ∅
  rw [no_markers] at h
  have a : i ∈ toggle ({i,j} : Set I) ∅ := fun k => (k.mp (.inl rfl)).elim
  have b : j ∈ toggle ({i,j} : Set I) ∅ := fun k => (k.mp (.inr rfl)).elim
  have s : (∅ : Set I) ∈ ({∅,{i,j}} : Set (Set I)) := .inl rfl
  obtain ⟨V,v⟩ := has_room.mp (h (varies s (.inr rfl) a))
  have u : V ∈ rooms (diagonal i j ∅ {i,j}) {i} := by
    intro W l
    rcases v l with rfl|rfl
    · exact .inl (fun _ _ => (entry _).refl _)
    exact .inr (fun _ _ => (entry _).refl _)
  rw [diagonal_excludes b n] at u
  exact u.elim

#print axioms marked_finite
#print axioms marked_cubes
#print axioms marked_independent
#print axioms dense_marked
#print axioms no_markers
#print axioms marked_failure

end Cubes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
