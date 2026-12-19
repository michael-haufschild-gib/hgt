import GaloisForLFunctions.HTGeometry.Distinctions.InfiniteSides

/-!
# The cardinal filtration of ignored differences

The largest ideal contained in a linear kernel is intrinsic. Whenever
the inputs have no names this ideal is the empty-difference ideal, the
whole powerset, or the differences strictly below a single infinite
cardinal. Every such cutoff occurs.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Laws

open Records
universe u

open Cardinal

variable {I : Type u} {K : Set (Set I)} {S T : Set I}

theorem core_subset : core K ⊆ K := fun _ h => h _ Set.Subset.rfl

theorem Linear.ideal (l : Linear K) : Ideal (core K) := by
  refine ⟨fun T k => ?_,fun _ _ h t A i => h A (i.trans t),?_⟩
  · rw [Set.subset_empty_iff.mp k]; exact l.1
  intro S T h k D i
  have p := h (D ∩ S) Set.inter_subset_right
  have q := k (D \ S) (fun _ w => (i w.1).resolve_left w.2)
  exact toggle_parts D S ▸ l.2 p q

theorem greatest (l : Linear K) : IsGreatest {J | Ideal J ∧ J ⊆ K} (core K) :=
  ⟨⟨l.ideal,core_subset⟩,fun _ w _ p _ q => w.2 (w.1.2.1 p q)⟩

theorem Invariant.core_law (w : Invariant K) : Invariant (core K) := by
  intro e S
  constructor
  · intro t A i
    exact (w e _).mp (t _ (Set.preimage_mono i))
  intro t A i
  exact (w.image e _).mp (t _ ((Set.image_mono i).trans (Set.image_preimage_subset _ _)))

/-- A proper symmetric ideal never contains a set of full size. -/
theorem Ideal.smaller [Infinite I] (d : Ideal K) (w : Invariant K)
    (p : Set.univ ∉ K) (i : S ∈ K) : #S < #I := by
  by_contra n
  have a := le_antisymm (Cardinal.mk_set_le S) (le_of_not_gt n)
  have b : #↥Sᶜ ≤ #S := (Cardinal.mk_set_le _).trans_eq a.symm
  have c : Sᶜ ∈ K := by
    rcases b.eq_or_lt with k|k
    · exact (w.sizes k.symm (by rw [compl_compl]; exact k)).mp i
    obtain ⟨A,l,t⟩ := Cardinal.le_mk_iff_exists_subset.mp b
    have r := k.trans_le (Cardinal.mk_set_le S)
    exact (w.sizes t (Cardinal.mk_compl_eq_mk_compl_infinite (t.trans_lt r) r)).mp (d.2.1 i l)
  exact p (Set.union_compl_self S ▸ d.2.2 i c)

theorem Ideal.monotone [Infinite I] (d : Ideal K) (w : Invariant K)
    (i : S ∈ K) (m : #T ≤ #S) : T ∈ K := by
  by_cases p : Set.univ ∈ K
  · exact d.2.1 p (Set.subset_univ _)
  obtain ⟨U,l,c⟩ := Cardinal.le_mk_iff_exists_subset.mp m
  have r := m.trans_lt (d.smaller w p i)
  exact (w.sizes c (Cardinal.mk_compl_eq_mk_compl_infinite (c.trans_lt r) r)).mp (d.2.1 i l)

def below (I : Type u) (c : Cardinal.{u}) : Set (Set I) := {S | #S < c}

theorem size_preimage (e : Equiv.Perm I) (S : Set I) : #↥(e ⁻¹' S) = #S :=
  Cardinal.mk_congr (e.subtypeEquiv (p := fun i => e i ∈ S) (q := fun i => i ∈ S)
    (fun _ => Iff.rfl))

theorem below_ideal (I : Type u) {c : Cardinal.{u}} (h : ℵ₀ ≤ c) :
    Ideal (below I c) ∧ Invariant (below I c) := by
  have z : #(∅ : Set I) < ℵ₀ := Cardinal.mk_lt_aleph0_iff.mpr (Set.finite_coe_iff.mpr Set.finite_empty)
  refine ⟨⟨z.trans_le h,fun _ _ i k => (Cardinal.mk_le_mk_of_subset k).trans_lt i,
    fun S T i j => (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt h i j)⟩,?_⟩
  intro e S
  change #↥(e ⁻¹' S) < c ↔ #S < c
  rw [size_preimage]

theorem bound [Infinite I] (d : Ideal K) (w : Invariant K) (p : Set.univ ∉ K) :
    ∃ S : Set I, S ∉ K ∧ K = below I #S := by
  have wf : WellFounded (fun S T : Set I => #S < #T) :=
    InvImage.wf (fun S : Set I => #S) Cardinal.lt_wf
  obtain ⟨S,g,m⟩ := wf.has_min Kᶜ ⟨Set.univ,p⟩
  refine ⟨S,g,Set.ext fun T => ?_⟩
  exact ⟨fun i => lt_of_not_ge (fun k => g (d.monotone w i k)),
    fun h => by_contra fun k => m _ k h⟩

theorem Ideal.only_zero (d : Ideal K) (w : Invariant K) (m : ¬Singles K) : K = {∅} := by
  ext S
  rw [Set.mem_singleton_iff]
  exact ⟨fun t => Set.eq_empty_iff_forall_notMem.mpr fun x k =>
    no_singles w m x (d.2.1 t (Set.singleton_subset_iff.mpr k)),by rintro rfl; exact d.1⟩

theorem ideal_cutoff [Infinite I] :
    Ideal K ∧ Invariant K ↔ K = {∅} ∨ K = Set.univ ∨
      ∃ c : Cardinal.{u}, ℵ₀ ≤ c ∧ c ≤ #I ∧ K = below I c := by
  constructor
  · rintro ⟨d,w⟩
    by_cases p : Set.univ ∈ K
    · exact .inr (.inl (Set.eq_univ_of_forall fun S => d.2.1 p (Set.subset_univ S)))
    by_cases h : Singles K
    · obtain ⟨S,n,r⟩ := bound d w p
      have inf : ℵ₀ ≤ #S := le_of_not_gt fun t => n ((ideal_iff.mp d).1.of_finite h
        (Set.finite_coe_iff.mp (Cardinal.mk_lt_aleph0_iff.mp t)))
      exact .inr (.inr ⟨_,inf,Cardinal.mk_set_le _,r⟩)
    exact .inl (d.only_zero w h)
  rintro (rfl|rfl|⟨c,g,_,rfl⟩)
  · refine ⟨ideal_iff.mpr ⟨(zero_law I).1,?_⟩,(zero_law I).2⟩
    intro S T i j
    rw [Set.mem_singleton_iff.mp i] at j
    exact Set.subset_empty_iff.mp j
  · exact ⟨ideal_iff.mpr ⟨(total_law I).1,fun _ _ _ _ => Set.mem_univ _⟩,(total_law I).2⟩
  exact below_ideal _ g

#print axioms greatest
#print axioms Invariant.core_law
#print axioms Ideal.smaller
#print axioms Ideal.monotone
#print axioms below_ideal
#print axioms bound
#print axioms ideal_cutoff

end Laws

end GaloisForLFunctions.HTGeometry.Distinctions
