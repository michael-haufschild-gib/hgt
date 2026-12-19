import GaloisForLFunctions.HTGeometry.Distinctions.Families.GeneratorDuality
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# The loss from replacing intersections by their observable cores

Intersect rows answering 01 with rows answering 10. Recover each
intersection by the generators it contains, taking every row as an
available generator. Repetitions after this recovery measure exactly the
cost of passing from ambient intersections to meets inside the family.
-/

open scoped Classical FinsetFamily
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I : Type*} {C : Set (Set I)} {S T : Set I} {x y z : I}

/-- Apply the failed-generator test twice, using the actual table as
the list of generators. -/
def core (C : Set (Set I)) (S : Set I) :=
  denied (transpose (Subtype.val : C → Set I)) (denied Subtype.val S)

theorem core_at : x ∈ core C S ↔ ∃ T ∈ C, x ∈ T ∧ T ⊆ S := by
  rw [core,recover_at]
  exact ⟨fun ⟨T,p,q⟩ => ⟨_,T.property,p,q⟩,fun ⟨T,t,p,q⟩ => ⟨⟨T,t⟩,p,q⟩⟩

theorem core_subset (C : Set (Set I)) (S : Set I) : core C S ⊆ S := by
  intro i h
  obtain ⟨_,_,p,q⟩ := core_at.mp h
  exact q p

theorem core_eq (s : S ∈ C) : core C S = S :=
  Set.Subset.antisymm (core_subset _ _) fun _ p => core_at.mpr ⟨S,s,p,Set.Subset.rfl⟩

theorem core_missing (p : x ∉ S) : core (negative C x) S = core C S := by
  refine Set.ext fun i => ?_
  rw [core_at,core_at]
  exact ⟨fun ⟨T,t,m,l⟩ => ⟨T,t.1,m,l⟩,
    fun ⟨T,t,m,l⟩ => ⟨T,⟨t,fun q => p (l q)⟩,m,l⟩⟩

theorem core_empty (C : Set (Set I)) : core (insert ∅ C) = core C := by
  refine funext fun S => Set.ext fun i => ?_
  rw [core_at,core_at]
  constructor
  · rintro ⟨T,(rfl|t),m,l⟩
    · exact (Set.notMem_empty _ m).elim
    exact ⟨T,t,m,l⟩
  exact fun ⟨T,t,m,l⟩ => ⟨T,Or.inr t,m,l⟩

/-- The 01 class in the indicated order. -/
def opposite (C : Set (Set I)) (x y : I) := affirmative (negative C x) y

def bothNo (C : Set (Set I)) (x y : I) := negative (negative C x) y

def bothYes (C : Set (Set I)) (x y : I) := affirmative (affirmative C x) y

/-- Count distinct intersections, regardless of the number of presentations. -/
def crosses (C : Set (Set I)) (x y : I) :=
  {Q | ∃ S ∈ opposite C x y, ∃ T ∈ opposite C y x, S ∩ T = Q}

def meetLoss (C : Set (Set I)) (x y : I) :=
  (crosses C x y).ncard - (core C '' crosses C x y).ncard

theorem crosses_mono {F : Set (Set I)} (l : F ⊆ C) (x y : I) :
    crosses F x y ⊆ crosses C x y := by
  rintro _ ⟨S,s,T,t,rfl⟩
  exact ⟨S,⟨⟨l s.1.1,s.1.2⟩,s.2⟩,T,⟨⟨l t.1.1,t.1.2⟩,t.2⟩,rfl⟩

theorem meetLoss_empty (C : Set (Set I)) (x y : I) :
    meetLoss (insert ∅ C) x y = meetLoss C x y := by
  have e (x y : I) : opposite (insert ∅ C) x y = opposite C x y := by
    refine Set.ext fun S => ⟨fun s => ?_,fun s => ⟨⟨Or.inr s.1.1,s.1.2⟩,s.2⟩⟩
    exact ⟨⟨s.1.1.resolve_left (fun r => Set.notMem_empty y (r ▸ s.2)),s.1.2⟩,s.2⟩
  simp only [meetLoss,crosses,e,core_empty]

variable [Finite I]

theorem core_mem (u : UnionClosed C) (e : ∅ ∈ C) (S : Set I) : core C S ∈ C := by
  let D := {R ∈ C | R ⊆ S}
  obtain ⟨R,⟨r,l⟩,m⟩ := (Set.toFinite D).exists_maximal ⟨_,e,Set.empty_subset _⟩
  have t : R ⊆ core C S := fun i p => core_at.mpr ⟨R,r,p,l⟩
  have v : core C S ⊆ R := by
    intro i p
    obtain ⟨T,q,b,s⟩ := core_at.mp p
    have a : R ∪ T ∈ D := ⟨u _ r _ q,Set.union_subset l s⟩
    exact m a Set.subset_union_left (Or.inr b)
  exact Set.Subset.antisymm t v ▸ r

private theorem collision_mono {X Y : Type*} [Finite X] [Finite Y]
    (f : X → Y) {A B : Set X} (l : A ⊆ B) :
    A.ncard - (f '' A).ncard ≤ B.ncard - (f '' B).ncard := by
  have p : f '' B ⊆ f '' A ∪ f '' (B \ A) := by
    rintro _ ⟨x,h,rfl⟩
    by_cases q : x ∈ A
    · exact Or.inl ⟨x,q,rfl⟩
    exact Or.inr ⟨x,⟨h,q⟩,rfl⟩
  have b := (Set.ncard_le_ncard p).trans (Set.ncard_union_le _ _)
  have a : (f '' (B \ A)).ncard ≤ (B \ A).ncard := Set.ncard_image_le
  have z := Set.ncard_sdiff_add_ncard_of_subset l
  omega

/-- Fixing any column absent can remove collisions but cannot create them. -/
theorem meetLoss_negative (C : Set (Set I)) (x y z : I) :
    meetLoss (negative C z) x y ≤ meetLoss C x y := by
  have l : negative C z ⊆ C := fun _ s => s.1
  have e : core (negative C z) '' crosses (negative C z) x y =
      core C '' crosses (negative C z) x y := by
    have a (Q) (q : Q ∈ crosses (negative C z) x y) :
        core (negative C z) Q = core C Q := by
      obtain ⟨_,s,_,_,rfl⟩ := q
      exact core_missing (fun h => s.1.1.2 h.1)
    refine Set.ext fun T => ⟨?_,?_⟩
    · rintro ⟨Q,q,rfl⟩
      exact ⟨Q,q,(a Q q).symm⟩
    rintro ⟨Q,q,rfl⟩
    exact ⟨Q,q,a Q q⟩
  unfold meetLoss
  rw [e]
  exact collision_mono _ (crosses_mono l x y)

theorem core_count (u : UnionClosed C) (e : ∅ ∈ C) (x y : I) :
    (crosses C x y).ncard ≤ (bothNo C x y).ncard + meetLoss C x y := by
  have l : core C '' crosses C x y ⊆ bothNo C x y := by
    rintro _ ⟨_,⟨S,s,T,t,rfl⟩,rfl⟩
    exact ⟨⟨core_mem u e _,fun p => s.1.2 (core_subset _ _ p).1⟩,
      fun p => t.1.2 (core_subset _ _ p).2⟩
  have b := Set.ncard_le_ncard l
  unfold meetLoss
  omega

/-- Daykin's inequality in the ambient powerset, with the union side
restricted by union closure. -/
theorem opposite_product (u : UnionClosed C) (x y : I) :
    (opposite C x y).ncard * (opposite C y x).ncard ≤
      (crosses C x y).ncard * (bothYes C x y).ncard := by
  let A := (Set.toFinite (opposite C x y)).toFinset
  let B := (Set.toFinite (opposite C y x)).toFinset
  rw [Set.ncard_eq_toFinset_card,Set.ncard_eq_toFinset_card (opposite C y x),
    Set.ncard_eq_toFinset_card (crosses C x y),Set.ncard_eq_toFinset_card (bothYes C x y)]
  refine (Finset.le_card_infs_mul_card_sups A B).trans
    (Nat.mul_le_mul (Finset.card_le_card ?_) (Finset.card_le_card ?_))
  · intro Q q
    obtain ⟨S,s,T,t,rfl⟩ := Finset.mem_infs.mp q
    exact (Set.Finite.mem_toFinset _).mpr
      ⟨S,(Set.Finite.mem_toFinset _).mp s,T,(Set.Finite.mem_toFinset _).mp t,rfl⟩
  intro Q q
  obtain ⟨S,s,T,t,rfl⟩ := Finset.mem_sups.mp q
  have a : S ∈ opposite C x y := (Set.Finite.mem_toFinset _).mp s
  have b : T ∈ opposite C y x := (Set.Finite.mem_toFinset _).mp t
  exact (Set.Finite.mem_toFinset _).mpr
    ⟨⟨u _ a.1.1 _ b.1.1,Or.inr b.2⟩,Or.inl a.2⟩

theorem compressed_product (u : UnionClosed C) (e : ∅ ∈ C) (x y : I) :
    (opposite C x y).ncard * (opposite C y x).ncard ≤
      ((bothNo C x y).ncard + meetLoss C x y) * (bothYes C x y).ncard :=
  (opposite_product u x y).trans (Nat.mul_le_mul_right _ (core_count u e x y))

#print axioms core_at
#print axioms core_subset
#print axioms core_eq
#print axioms core_missing
#print axioms core_empty
#print axioms crosses_mono
#print axioms meetLoss_empty
#print axioms core_mem
#print axioms meetLoss_negative
#print axioms core_count
#print axioms opposite_product
#print axioms compressed_product

end GaloisForLFunctions.HTGeometry.Distinctions.Families
