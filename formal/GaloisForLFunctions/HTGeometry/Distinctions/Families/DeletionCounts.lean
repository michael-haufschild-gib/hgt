import GaloisForLFunctions.HTGeometry.Distinctions.Families.VertexDeletion

/-!
# Counting blocked deletions in the transpose

Two incident edges meeting just at v cannot both fit on a row
where v needs another vertex. Their containment counts become
ordinary column frequencies on the other side of the transpose.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I J : Type*} {G : I → Set J} {D : Set (Set I)} {i : I} {x y : J}

def active (G : I → Set J) := {i | (G i).Nonempty}

def blockedRows (D : Set (Set I)) (i : I) := {T ∈ D | i ∈ locked D T}

def dependentRows (D : Set (Set I)) (i : I) := {T ∈ D | i ∈ dependent D T}

theorem transposed_active (G : I → Set J) (T : Set I)
    (t : T ∈ generated (transpose G)) : T ⊆ active G := by
  intro i b
  obtain ⟨x,p,_⟩ := t i b
  exact ⟨x,p⟩

theorem missed_edge (p : x ∈ G i) (q : y ∈ G i)
    (h : ∀ j, x ∈ G j → y ∈ G j → j = i) :
    let D := generated (transpose G)
    dependentRows D i ⊆ (affirmative D i \ containing D (transpose G x)) ∪
      (affirmative D i \ containing D (transpose G y)) := by
  dsimp only
  rintro T ⟨t,v,j,_,a⟩
  by_cases w : transpose G x ⊆ T
  · exact Or.inr ⟨⟨t,v⟩,fun l => a.1 (h j
      (a.2 _ (generator _ x) w p) (a.2 _ (generator _ y) l.2 q)).symm⟩
  exact Or.inl ⟨⟨t,v⟩,fun l => w l.2⟩

variable [Finite I]

theorem deletion_excess (D : Set (Set I)) (i : I) :
    2 * frequency D i ≤ D.ncard + (blockedRows D i).ncard := by
  have l : blockedRows D i ⊆ affirmative D i := fun _ t => ⟨t.1,t.2.1⟩
  have a : (affirmative D i \ blockedRows D i).ncard ≤ (negative D i).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun T => T \ {i}) ?_ ?_
    · intro T t
      exact ⟨by_contra fun n => t.2 ⟨t.1.1,t.1.2,n⟩,fun p => p.2 rfl⟩
    intro S s T t e
    have b := congrArg (fun Q => insert i Q) e
    change insert i (S \ {i}) = insert i (T \ {i}) at b
    rwa [Set.insert_sdiff_singleton,Set.insert_sdiff_singleton,
      Set.insert_eq_of_mem s.1.2,Set.insert_eq_of_mem t.1.2] at b
  have b := Set.ncard_sdiff_add_ncard_of_subset l
  change _ + _ = frequency D i at b
  have c := frequency_add_negative D i
  omega

theorem transpose_total (G : I → Set J) (f : Set (Set I) → Set I → Set I)
    (l : ∀ D T, f D T ⊆ T) :
    let D := generated (transpose G)
    sumOn (active G) (fun i => {T ∈ D | i ∈ f D T}.ncard) =
      sumOn D (fun T => (f D T).ncard) := by
  let D := generated (transpose G)
  change sumOn (active G) (fun i => {T ∈ D | i ∈ f D T}.ncard) =
    sumOn D (fun T => (f D T).ncard)
  rw [sumOn_swap (active G) D (fun i T => i ∈ f D T)]
  unfold sumOn
  refine Finset.sum_congr rfl fun T t => ?_
  have m : T ∈ D := (Set.Finite.mem_toFinset _).mp t
  have e : {i ∈ active G | i ∈ f D T} = f D T :=
    Set.ext fun _ => ⟨fun p => p.2,fun q => ⟨transposed_active G _ m (l _ _ q),q⟩⟩
  exact congrArg Set.ncard e

variable [Finite J]

theorem dependency_cost (p : x ∈ G i) (q : y ∈ G i)
    (h : ∀ j, x ∈ G j → y ∈ G j → j = i) :
    let D := generated (transpose G)
    (dependentRows D i).ncard + (generated G).ncard ≤
      (blockedRows D i).ncard + frequency (generated G) x + frequency (generated G) y := by
  let D := generated (transpose G)
  have c (z) (a : z ∈ G i) : containing D (transpose G z) ⊆ affirmative D i :=
    fun _ t => ⟨t.1,t.2 a⟩
  have d := (Set.ncard_le_ncard (missed_edge p q h)).trans (Set.ncard_union_le _ _)
  have g (z) (a : z ∈ G i) :
      (affirmative D i \ containing D (transpose G z)).ncard +
        (containing D (transpose G z)).ncard = frequency D i :=
    Set.ncard_sdiff_add_ncard_of_subset (c z a)
  have b := g x p
  have v := g y q
  have l := deletion_excess D i
  have a := dual_frequency G x
  have t := dual_frequency G y
  have r := dual_card G
  unfold D at b v l
  dsimp only
  omega

theorem deletion_balance (G : I → Set J)
    (h : ∀ i ∈ active G, ∃ x ∈ G i, ∃ y ∈ G i, ∀ j, x ∈ G j → y ∈ G j → j = i)
    {d : ℕ} (s : ∀ x, 2 * frequency (generated G) x + d ≤ (generated G).ncard) :
    let D := generated (transpose G)
    sumOn D (fun T => (dependent D T).ncard) + (active G).ncard * d ≤
      sumOn D (fun T => (locked D T).ncard) := by
  let D := generated (transpose G)
  have a (i) (t : i ∈ active G) : (dependentRows D i).ncard + d ≤ (blockedRows D i).ncard := by
    obtain ⟨x,p,y,q,r⟩ := h i t
    have b := dependency_cost p q r
    have f := s x
    have g := s y
    unfold D
    dsimp only at b
    omega
  have t := sumOn_le (A := active G)
    (f := fun i => (dependentRows D i).ncard + d)
    (g := fun i => (blockedRows D i).ncard) a
  rw [sumOn_add (active G) (fun i => (dependentRows D i).ncard) (fun _ => d),sumOn_const] at t
  dsimp only
  rw [← transpose_total G dependent (fun _ _ _ p => p.1),
    ← transpose_total G locked (fun _ _ _ p => p.1)]
  exact t

#print axioms transposed_active
#print axioms missed_edge
#print axioms deletion_excess
#print axioms transpose_total
#print axioms dependency_cost
#print axioms deletion_balance

end GaloisForLFunctions.HTGeometry.Distinctions.Families
