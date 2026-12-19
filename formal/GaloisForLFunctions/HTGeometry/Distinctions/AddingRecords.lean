import GaloisForLFunctions.HTGeometry.Distinctions.ForbiddenFamilies

/-!
# Completing a family of records without changing any view

Adjoin all records individually permitted at every view. This is
the largest family with the same view projections. Its obstruction
to gluing is exactly the presence of a forbidden family in the
original records, which no addition of records can remove.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

def saturation (C H : Set (Set I)) :=
  {S | ∀ A ∈ H, ∃ T ∈ C, T ∈ block entry A S}

theorem into_sat : C ⊆ saturation C H :=
  fun S s _ _ => ⟨S,s,fun _ _ => (entry _).refl _⟩

theorem sat_mono {L : Set (Set I)} (l : C ⊆ L) : saturation C H ⊆ saturation L H := by
  intro S h A a
  obtain ⟨T,t,m⟩ := h A a
  exact ⟨T,l t,m⟩

theorem sat_closed : saturation (saturation C H) H = saturation C H := by
  refine Set.Subset.antisymm ?_ into_sat
  intro S h A a
  obtain ⟨T,t,m⟩ := h A a
  obtain ⟨U,u,k⟩ := t A a
  exact ⟨U,u,fun i l => (entry i).trans (m _ l) (k _ l)⟩

theorem sat_extends (C H : Set (Set I)) : ExtendsRecords (saturation C H) H := by
  intro S t
  exact ⟨S,sat_closed.le t,fun _ _ _ _ => (entry _).refl _⟩

theorem extension_covered (h : ⋃₀ H = Set.univ) :
    ExtendsRecords C H ↔ saturation C H = C := by
  constructor
  · intro t
    refine Set.Subset.antisymm ?_ into_sat
    intro S s
    obtain ⟨T,k,u⟩ := t _ s
    have e : T = S := by
      ext i
      have b : i ∈ ⋃₀ H := h.ge (Set.mem_univ _)
      obtain ⟨A,a,l⟩ := b
      exact match_iff.mp (u A a) i l
    exact e ▸ k
  intro e S t
  exact ⟨S,e.le t,fun _ _ _ _ => (entry _).refl _⟩

variable [Fintype I] [AddCommGroup R] {w v : Set I → R}

theorem sat_project (a : A ∈ H) (s : Supported (saturation C H) w)
    [LinearOrder R] [IsOrderedAddMonoid R] (p : Positive w) :
    ∃ v, Supported C v ∧ Positive v ∧ Agree v w A := by
  have choices (S : Set I) : ∃ T, w S ≠ 0 → T ∈ C ∧ T ∈ block entry A S := by
    by_cases b : w S = 0
    · exact ⟨S,fun n => (n b).elim⟩
    have t : S ∈ saturation C H := by_contra fun l => b (s _ l)
    obtain ⟨T,k⟩ := t A a
    exact ⟨T,fun _ => k⟩
  choose f q using choices
  exact ⟨_,send_stays (fun _ n => (q _ n).1),p.send f,send_preserves (fun _ n => (q _ n).2)⟩

theorem Avoids.saturated (g : Avoids C H) : PositiveGlue (saturation C H) H ℤ := by
  apply meets_iff.mpr
  intro z k p u
  have choices (A : Set I) : ∃ v, A ∈ H → Supported C v ∧ Positive v ∧ Agree v (z A) A := by
    by_cases a : A ∈ H
    · obtain ⟨v,t⟩ := sat_project a (k.1 _ a) (p _ a)
      exact ⟨v,fun _ => t⟩
    exact ⟨0,fun t => (a t).elim⟩
  choose y q using choices
  have ky : Compatible C H y := ⟨fun _ a => (q _ a).1,
    fun _ a _ b => ((q _ a).2.2.mono Set.inter_subset_left).trans
      ((k.2 _ a _ b).trans ((q _ b).2.2.symm.mono Set.inter_subset_right))⟩
  have nz : (footprint H y).Nonempty := by
    obtain ⟨⟨A,T⟩,a,t⟩ := u
    obtain ⟨S,b,_⟩ := (p A a).partner (q A a).2.2.symm t
    exact ⟨(A,S),a,b⟩
  have r : footprint H y ∈ possible C H ℤ := ⟨y,ky,fun _ a => (q _ a).2.1,rfl⟩
  obtain ⟨F,h,l⟩ := atomic_below r nz
  have rf : F ∈ possible (saturation C H) H ℤ := by
    obtain ⟨t,m⟩ := possible_restrict.mp h.1
    exact possible_restrict.mpr ⟨t,m.trans into_sat⟩
  obtain ⟨S,s,f⟩ := (avoids_iff.mp g _ h).extend rf (sat_extends _ _)
  refine ⟨S,s,fun A a => ?_⟩
  obtain ⟨T,t,b⟩ := f A a
  obtain ⟨U,d,e⟩ := (q _ a).2.1.partner (q _ a).2.2 (l t).2
  exact ⟨U,⟨a,d⟩,fun i j => (entry i).trans (b _ j) (e _ j)⟩

variable [LinearOrder R] [IsOrderedAddMonoid R] [Nontrivial R]

theorem saturation_test (h : H.Nonempty) : PositiveGlue (saturation C H) H R ↔ Avoids C H :=
  ⟨fun g _ t p => ((all_record_families h).mp g).2 _ t (p.trans into_sat),
    fun k => same_groups.mpr k.saturated⟩

theorem can_extend (h : H.Nonempty) :
    (∃ L, C ⊆ L ∧ PositiveGlue L H R) ↔ Avoids C H :=
  ⟨fun ⟨_,l,g⟩ _ t p => ((all_record_families h).mp g).2 _ t (p.trans l),
    fun k => ⟨_,into_sat,(saturation_test h).mpr k⟩⟩

#print axioms sat_mono
#print axioms sat_closed
#print axioms sat_extends
#print axioms extension_covered
#print axioms sat_project
#print axioms Avoids.saturated
#print axioms saturation_test
#print axioms can_extend

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
