import GaloisForLFunctions.HTGeometry.Distinctions.ArbitrarilyLongNecessaryLoops

/-!
# When simultaneous replacement is forced

The binary law determines all samples meeting finitely many copies. If every item generates the largest closed set, even infinitely many copies add no further freedom.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

variable {N : Set (Set Y)} {a b : X → Y} {I J : Type*} {i j l : I} {r : Y → Set X}
  {g : Complete M} {d : Complete N} {e f : Equiv.Perm (Closed M)}
  {u v : X → Set X}

variable {K L : Set (Set (I × X))} {E D : I → Equiv.Perm (Closed M)}
  {z : Set (I × X) → Closed M}

variable {U₀ V₀ : Set (I × X)} {w : Set (I × X) → Closed M}

/-- The least closed state for the union can be tested by upper bounds. -/
theorem AllJoins.test (z : Set Y → Closed M) :
    AllJoins z ↔ ∀ U R, z U ≤ R ↔ ∀ y ∈ U, z {y} ≤ R := by
  refine ⟨fun b U R => b.singletons R,fun h A R => ?_⟩
  rw [h]
  constructor
  · intro a U u
    exact (h _ _).mpr fun y l => a y ⟨_,u,l⟩
  rintro a y ⟨U,t,l⟩
  exact (h _ _).mp (a U t) y l

theorem Joins.monotone {z : Set Y → Closed M} (h : Joins g z) {U V : Set Y} (l : U ⊆ V) :
    z U ≤ z V := by
  have b : blend g (z U) (z V) ≤ z V := (h U V).symm.le.trans
    (congrArg z (Set.union_eq_right.mpr l)).le
  exact ((blend_le g _ _ _).mp b).1

theorem Symmetry.all (h : Symmetry M e) (g : Complete M) :
    e (close g Set.univ) = close g Set.univ := by
  have top (R : Closed M) : R ≤ close g Set.univ :=
    (back g R).ge.trans ((contained g).mpr ((Set.subset_univ _).trans (holds _ _)))
  exact le_antisymm (top _) ((h.inverse.above.mp (top (e.symm (close g Set.univ)))))

/-- Two evaluations preserving binary joins agree on any sample touching
finitely many populations if they agree within each population. -/
theorem Joins.finite_support (h : Joins g z) (t : Joins g w)
    (b : ∀ i S, z (port i '' S) = w (port i '' S)) (i : I) {D : Set I} (f : D.Finite) :
    ∀ U : Set (I × X), (∀ p ∈ U, p.1 ∈ D) → z U = w U := by
  induction D,f using Set.Finite.induction_on with
  | empty =>
    intro U u
    have a := b i ∅
    have c : U = ∅ := Set.eq_empty_of_forall_notMem fun _ l => u _ l
    rwa [Set.image_empty,← c] at a
  | @insert j D _ _ ih =>
    intro U u
    let S := {x | (j,x) ∈ U}
    let V := {p : I × X | p ∈ U ∧ p.1 ∈ D}
    have e : U = port j '' S ∪ V := by
      apply Set.ext
      rintro ⟨k,x⟩
      constructor
      · intro a
        rcases u (k,x) a with l|l
        · change k = j at l
          subst k
          exact .inl ⟨x,a,rfl⟩
        exact .inr ⟨a,l⟩
      rintro (⟨y,c,r⟩|l)
      · exact r ▸ (show port j y ∈ U from c)
      exact l.1
    rw [e,h,t,b,ih V (fun _ l => l.2)]

theorem Value.from_slices [Finite I] (h : Exhaustive M K) (t : Value K (port i) z)
    (a : Coordinates g K i E) : z = collect g E := by
  have r : Realizes g z E := fun j => (t.matches g (h.1 i)).mp (a.2 j)
  have b (j : I) (S : Set X) : z (port j '' S) = collect g E (port j '' S) :=
    (r j S).trans (a.1.realizes g j S).symm
  exact funext fun _ => (t.joins g (h.1 i)).finite_support (joins_collect _ _) b i
    (Set.toFinite Set.univ) _ (fun _ _ => Set.mem_univ _)

theorem Exhaustive.stable_finitely_many [Finite I] (g : Complete M)
    (h : Exhaustive M K) (i : I) : Complete K := by
  obtain ⟨E,a,_⟩ := h.coordinates g i
  obtain ⟨z,t,_⟩ := evaluation g (h.1 i) (h.2 i)
  exact (t.complete_iff g (h.1 i)).mpr (by rw [t.from_slices h a];exact all_collect _ _)

/-- All nonempty samples occupy the largest observable state. -/
def AllTop (M : Set (Set X)) :=
  ∀ x, profile M {x} = profile M Set.univ

theorem Exhaustive.stable_all_top (g : Complete M) (h : Exhaustive M K)
    (i : I) (b : AllTop M) : Complete K := by
  obtain ⟨E,a,_⟩ := h.coordinates g i
  obtain ⟨z,t,_⟩ := evaluation g (h.1 i) (h.2 i)
  have r : Realizes g z E := fun j => (t.matches g (h.1 i)).mp (a.2 j)
  have l : Joins g z := t.joins g (h.1 i)
  apply (t.complete_iff g (h.1 i)).mpr
  apply (AllJoins.test z).mpr
  intro U R
  refine ⟨fun e _ m => (l.monotone (Set.singleton_subset_iff.mpr m)).trans e,?_⟩
  intro u
  by_cases p : U.Nonempty
  · obtain ⟨⟨j,x⟩,k⟩ := p
    have m := u _ k
    have v := r j {x}
    rw [Set.image_singleton,(close_equal g).mpr (b x),(a.1 j).all] at v
    change z {port j x} ≤ R at m
    rw [v] at m
    exact ((back g (z U)).ge.trans
      ((contained g).mpr ((Set.subset_univ _).trans (holds M Set.univ)))).trans m
  have m := t.based g (h.1 i) ∅
  rw [Set.image_empty] at m
  rw [Set.not_nonempty_iff_eq_empty.mp p,m]
  exact (contained g).mpr (Set.empty_subset _)

#print axioms AllJoins.test
#print axioms Joins.monotone
#print axioms Symmetry.all
#print axioms Joins.finite_support
#print axioms Value.from_slices
#print axioms Exhaustive.stable_finitely_many
#print axioms Exhaustive.stable_all_top

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
