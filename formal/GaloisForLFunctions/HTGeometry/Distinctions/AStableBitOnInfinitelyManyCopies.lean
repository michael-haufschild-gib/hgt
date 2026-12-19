import GaloisForLFunctions.HTGeometry.Distinctions.FiniteSupportAndStability

/-!
# The exact boundary for infinite mixtures

Exhaustive copies determine all observations at any arity precisely when there are only finitely many copies or every point already occupies the top state. The counterexample separates two items on countably many copies.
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

/-- Samples on infinitely many copies receive the top value, even if their
restrictions on all finite groups of copies would permit a lower value. -/
def saturated (g : Complete M) (U : Set (I × X)) : Closed M :=
  close g (if (Prod.fst '' U).Finite then Prod.snd '' U else Set.univ)

theorem saturated_joins (g : Complete M) (I : Type*) :
    Joins g (saturated (I := I) g) := by
  intro U V
  rw [saturated,saturated,saturated,blend_close,Set.image_union,Set.image_union,
    Set.finite_union]
  by_cases h : (Prod.fst '' U).Finite <;> by_cases b : (Prod.fst '' V).Finite <;>
    simp [h,b]

theorem saturated_on_one (g : Complete M) (i : I) :
    Based g (port i) (saturated g) := by
  intro S
  have b : (Prod.fst '' (port i '' S)).Finite := by
    apply (Set.finite_singleton i).subset
    rintro _ ⟨_,⟨x,_,rfl⟩,rfl⟩
    rfl
  have k : Prod.snd ∘ port i = (id : X → X) := rfl
  rw [saturated,if_pos b,← Set.image_comp,k,Set.image_id]

theorem saturated_exhausts (g : Complete M) (I : Type*) :
    Exhaustive M (painted (saturated (I := I) g)) :=
  ⟨fun i => (saturated_on_one g i).presents,
    fun i => ((saturated_joins g I).value (saturated_on_one g i)).exhausts⟩

theorem saturated_iff [Infinite I] (g : Complete M) :
    Complete (painted (saturated (I := I) g)) ↔ AllTop M := by
  let i : I := Classical.choice (inferInstance : Nonempty I)
  have h := saturated_on_one g i
  have t := (saturated_joins g I).value h
  refine ⟨fun l x => ?_,(saturated_exhausts g I).stable_all_top g i⟩
  let S : Set (I × X) := {p | p.2 = x}
  have k : Prod.fst '' S = Set.univ :=
    Set.eq_univ_of_forall fun j => ⟨(j,x),rfl,rfl⟩
  have r : saturated g S ≤ close g {x} := by
    apply ((t.every_join g h.presents l).singletons _).mpr
    rintro ⟨j,y⟩ p
    change y = x at p
    subst y
    have u := saturated_on_one g j {x}
    rw [Set.image_singleton] at u
    exact u.le
  rw [saturated,k,if_neg Set.infinite_univ] at r
  apply (close_equal g).mp
  exact le_antisymm ((contained g).mpr ((Set.subset_univ _).trans (holds _ _))) r

/-- The exact boundary for recovering every mixed observation from coordinates. -/
theorem automatic_stability (g : Complete M) (i : I) :
    (∀ K : Set (Set (I × X)), Exhaustive M K → Complete K) ↔ Finite I ∨ AllTop M := by
  constructor
  · intro h
    by_cases b : Finite I
    · exact .inl b
    haveI : Infinite I := ⟨b⟩
    exact .inr ((saturated_iff (I := I) g).mp (h _ (saturated_exhausts g I)))
  rintro (b|t) K h
  · exact h.stable_finitely_many g i
  exact h.stable_all_top g i t

/-- The same population on every copy, with ordinary pooling. -/
def repeated (g : Complete M) (I : Type*) :=
  jointBit g (fun _ : I => Equiv.refl (Closed M))

theorem repeated_eval (g : Complete M) (U : Set (I × X)) :
    U ∈ repeated g I ↔ Prod.snd '' U ∈ M := by
  let E := fun _ : I => Equiv.refl (Closed M)
  change (close g (out (read g E) U)).val ∈ M ↔ _
  rw [colour,← out_ordinary Prod.snd]
  apply same_mark
  apply g.stable
  simp only [Set.image_image]
  exact congrArg (fun r => r '' U) (funext fun _ => g _)

theorem same_on_finite (g : Complete M) (h : (Prod.fst '' U₀).Finite) :
    U₀ ∈ painted (saturated g) ↔ U₀ ∈ repeated g I := by
  change (saturated g U₀).val ∈ M ↔ _
  rw [saturated,if_pos h,colour,repeated_eval]

/-- Two exhaustive records on countably many copies of two items. They
have the same minimum profile count and agree on every finite subsystem. -/
theorem indistinguishable_on_finite :
    ∃ K L : Set (Set (ℕ × Bool)), Exhaustive (full Bool) K ∧ Exhaustive (full Bool) L ∧
      rank K = rank (full Bool) ∧ rank L = rank (full Bool) ∧
      (∀ U, (Prod.fst '' U).Finite → (U ∈ K ↔ U ∈ L)) ∧
      ¬ Complete K ∧ Complete L ∧ K ≠ L := by
  have g := full_complete (X := Bool)
  have a := saturated_exhausts g ℕ
  have b : Family (full Bool) (fun _ : ℕ => Equiv.refl _) := fun _ => identity_symmetry _
  have l := b.exhaustive g
  have d := b.stable g 0
  have q : ¬Complete (painted (saturated (I := ℕ) g)) := by
    intro t
    have r := same_hull ((saturated_iff g).mp t true)
    rw [full_hull,full_hull] at r
    have e : false = true := r.ge (Set.mem_univ false)
    cases e
  exact ⟨_,_,a,l,a.rank_eq 0,l.rank_eq 0,fun _ h => same_on_finite g h,
    q,d,fun e => q (e.symm ▸ d)⟩

#print axioms saturated_joins
#print axioms saturated_on_one
#print axioms saturated_exhausts
#print axioms saturated_iff
#print axioms automatic_stability
#print axioms repeated_eval
#print axioms same_on_finite
#print axioms indistinguishable_on_finite

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
