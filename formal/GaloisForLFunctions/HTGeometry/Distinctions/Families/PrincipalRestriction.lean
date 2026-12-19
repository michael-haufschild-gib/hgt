import GaloisForLFunctions.HTGeometry.Distinctions.Families.Conditioning

/-!
# Restriction to a least failing principal ideal

Rows avoiding a column form another principal ideal. In any least
nontrivial ideal with no abundant column, deleting any active column
therefore makes another one abundant.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I : Type*} {C F : Set (Set I)} {R S T : Set I} {x y : I}

/-- All rows below the given support. -/
def below (C : Set (Set I)) (R : Set I) := {S ∈ C | S ⊆ R}

theorem below_sub (C : Set (Set I)) (R : Set I) : below C R ⊆ C := fun _ s => s.1

theorem below_empty (e : ∅ ∈ C) (R : Set I) : ∅ ∈ below C R := ⟨e,Set.empty_subset _⟩

theorem UnionClosed.below (u : UnionClosed C) (R : Set I) : UnionClosed (below C R) :=
  fun _ s _ t => ⟨u _ s.1 _ t.1,Set.union_subset s.2 t.2⟩

theorem below_core (C : Set (Set I)) (R : Set I) : below C (core C R) = below C R :=
  Set.ext fun S => ⟨fun s => ⟨s.1,s.2.trans (core_subset _ _)⟩,
    fun s => ⟨s.1,fun _ p => core_at.mpr ⟨S,s.1,p,s.2⟩⟩⟩

theorem negative_below (C : Set (Set I)) (R : Set I) (x : I) :
    negative (below C R) x = below C (core C (R \ {x})) := by
  rw [below_core]
  exact Set.ext fun _ => ⟨fun s => ⟨s.1.1,fun i p =>
    ⟨s.1.2 p,fun h => s.2 ((show i = x from h) ▸ p)⟩⟩,
    fun s => ⟨⟨s.1,fun _ p => (s.2 p).1⟩,fun p => (s.2 p).2 rfl⟩⟩

theorem core_below (C : Set (Set I)) (l : S ⊆ R) : core (below C R) S = core C S := by
  refine Set.ext fun i => ?_
  rw [core_at,core_at]
  exact ⟨fun ⟨T,t,p,q⟩ => ⟨T,t.1,p,q⟩,
    fun ⟨T,t,p,q⟩ => ⟨T,⟨t,q.trans l⟩,p,q⟩⟩

theorem opposite_mono (l : F ⊆ C) (x y : I) : opposite F x y ⊆ opposite C x y :=
  fun _ s => ⟨⟨l s.1.1,s.1.2⟩,s.2⟩

/-- Adding inputs can increase the number of distinct outputs by at
most the number of new inputs. -/
theorem image_loss_mono {X Y : Type*} [Finite X] [Finite Y]
    (f : X → Y) {A B : Set X} (l : A ⊆ B) :
    A.ncard - (f '' A).ncard ≤ B.ncard - (f '' B).ncard := by
  have p : f '' B ⊆ f '' A ∪ f '' (B \ A) := by
    rintro _ ⟨i,h,rfl⟩
    by_cases q : i ∈ A
    · exact Or.inl ⟨i,q,rfl⟩
    exact Or.inr ⟨i,⟨h,q⟩,rfl⟩
  have b := (Set.ncard_le_ncard p).trans (Set.ncard_union_le _ _)
  have a : (f '' (B \ A)).ncard ≤ (B \ A).ncard := Set.ncard_image_le
  have z := Set.ncard_sdiff_add_ncard_of_subset l
  omega

variable [Finite I]

theorem below_loss (C : Set (Set I)) (R : Set I) (x y : I) :
    meetLoss (below C R) x y ≤ meetLoss C x y := by
  let E := crosses (below C R) x y
  have a (Q) (q : Q ∈ E) : core (below C R) Q = core C Q := by
    obtain ⟨S,s,_,_,rfl⟩ := q
    exact core_below C (Set.inter_subset_left.trans s.1.1.2)
  have b : core (below C R) '' E = core C '' E := by
    refine Set.ext fun _ => ⟨?_,?_⟩
    · rintro ⟨Q,q,rfl⟩
      exact ⟨Q,q,(a Q q).symm⟩
    rintro ⟨Q,q,rfl⟩
    exact ⟨Q,q,a Q q⟩
  change E.ncard - (core (below C R) '' E).ncard ≤ _
  rw [b]
  exact image_loss_mono _ (crosses_mono (below_sub C R) x y)

private theorem nontrivial_after_no (r : R ∈ C) (p : x ∈ R)
    (n : ¬ Abundant (below C R) x) : (core C (R \ {x})).Nonempty := by
  have m : R ∈ affirmative (below C R) x := ⟨⟨r,Set.Subset.rfl⟩,p⟩
  have b := lt_of_le_of_lt (Nat.zero_le _) ((Set.ncard_pos (Set.toFinite _)).mpr ⟨R,m⟩)
  have a := rare_iff.mp n
  rw [negative_below] at a
  by_contra z
  have t : below C (core C (R \ {x})) ⊆ {∅} := fun S s =>
    Set.not_nonempty_iff_eq_empty.mp fun ⟨i,v⟩ => z ⟨i,s.2 v⟩
  have q := Set.ncard_le_ncard t
  rw [Set.ncard_singleton] at q
  omega

theorem abundant_below_active (e : ∅ ∈ C) (p : Abundant (below C R) y) : y ∈ R := by
  have a := (Set.ncard_pos (Set.toFinite _)).mpr ⟨∅,below_empty e R⟩
  change (below C R).ncard ≤ 2 * (affirmative (below C R) y).ncard at p
  have b : 0 < (affirmative (below C R) y).ncard := by omega
  obtain ⟨_,s,m⟩ := (Set.ncard_pos (Set.toFinite _)).mp b
  exact s.2 m

/-- Minimality is taken only over principal ideals of the given table.
Every deletion at the selected row has a surviving active winner. -/
theorem least_restriction (u : UnionClosed C) (e : ∅ ∈ C) (s : S ∈ C)
    (p : S.Nonempty) (n : ∀ i, ¬ Abundant C i) :
    ∃ R ∈ C, R.Nonempty ∧ (∀ i, ¬ Abundant (below C R) i) ∧
      ∀ x ∈ R, ∃ y ∈ R, y ≠ x ∧ Abundant (negative (below C R) x) y := by
  let A := {R ∈ C | R.Nonempty ∧ ∀ i, ¬ Abundant (below C R) i}
  have a : below C (core C Set.univ) = C := by
    rw [below_core]
    exact Set.ext fun _ => ⟨fun t => t.1,fun t => ⟨t,Set.subset_univ _⟩⟩
  obtain ⟨z,q⟩ := p
  have t : core C Set.univ ∈ A :=
    ⟨core_mem u e _,⟨z,core_at.mpr ⟨S,s,q,Set.subset_univ _⟩⟩,(by rw [a]; exact n)⟩
  obtain ⟨R,⟨r,m,w⟩,d⟩ := (Set.toFinite A).exists_minimal ⟨_,t⟩
  refine ⟨R,r,m,w,fun x v => ?_⟩
  rw [negative_below]
  let T := core C (R \ {x})
  have l : T ⊆ R \ {x} := core_subset _ _
  have b : ∃ y, Abundant (below C T) y := by
    by_contra h
    have g : T ∈ A := ⟨core_mem u e _,nontrivial_after_no r v (w _),
      fun y k => h ⟨y,k⟩⟩
    exact (l (d g (l.trans Set.sdiff_subset) v)).2 rfl
  obtain ⟨y,f⟩ := b
  have h := l (abundant_below_active e f)
  exact ⟨y,h.1,h.2,f⟩

#print axioms below_sub
#print axioms below_empty
#print axioms UnionClosed.below
#print axioms below_core
#print axioms negative_below
#print axioms core_below
#print axioms opposite_mono
#print axioms image_loss_mono
#print axioms below_loss
#print axioms abundant_below_active
#print axioms least_restriction

end GaloisForLFunctions.HTGeometry.Distinctions.Families
