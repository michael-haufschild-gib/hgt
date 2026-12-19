import GaloisForLFunctions.HTGeometry.Distinctions.Families.PrincipalRestriction

/-!
# A rise to half forces two union collisions

If every column is rare and deleting x makes y abundant, adjoining
any x-positive row to the 01 rows loses at least two distinct inputs.
One lost input would force every 11 row into the image. A distinguishing
column of the colliding inputs then gains the missing vote.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I : Type*} {C F : Set (Set I)} {K : Set I} {x y z : I}

def unionLoss (C : Set (Set I)) (x y : I) (K : Set I) :=
  (opposite C x y).ncard - ((fun S => S ∪ K) '' opposite C x y).ncard

def shortfall (C : Set (Set I)) (y : I) := (negative C y).ncard - frequency C y

def gain (C : Set (Set I)) (x y : I) :=
  (opposite C x y).ncard - (bothNo C x y).ncard

variable [Finite I]

theorem unionLoss_mono (l : F ⊆ C) (x y : I) (K : Set I) :
    unionLoss F x y K ≤ unionLoss C x y K :=
  image_loss_mono _ (opposite_mono l x y)

theorem shortfall_eq (n : ¬ Abundant C y) :
    0 < shortfall C y ∧ 2 * frequency C y + shortfall C y = C.ncard := by
  have t := frequency_add_negative C y
  unfold Abundant at n
  unfold shortfall
  omega

theorem rare_cells (v : ¬ Abundant C x) (w : ¬ Abundant C y) :
    (bothYes C x y).ncard < (bothNo C x y).ncard := by
  have a := split_yes C x y
  have b := split_no C x y
  have c := split_yes C y x
  have d := split_no C y x
  rw [bothYes_symm] at c
  rw [bothNo_symm] at d
  have f := frequency_add_negative C x
  have g := frequency_add_negative C y
  unfold Abundant at v w
  omega

theorem gain_cells (w : ¬ Abundant C y) (a : Abundant (negative C x) y) :
    (opposite C x y).ncard = (bothNo C x y).ncard + gain C x y ∧
    (opposite C y x).ncard = (bothYes C x y).ncard + gain C x y + shortfall C y := by
  have t := split_no C x y
  have b := split_yes C y x
  have c := split_no C y x
  rw [bothYes_symm] at b
  rw [bothNo_symm] at c
  have d := frequency_add_negative C y
  change (negative C x).ncard ≤ 2 * (opposite C x y).ncard at a
  unfold Abundant at w
  unfold gain shortfall
  omega

/-- Even reaching a tie requires more lost intersections than the
original shortfall. A positive gain costs twice as much again. -/
theorem tie_cost (u : UnionClosed C) (e : ∅ ∈ C)
    (v : ¬ Abundant C x) (w : ¬ Abundant C y) (a : Abundant (negative C x) y) :
    2 * gain C x y + shortfall C y < meetLoss C x y := by
  obtain ⟨b,c⟩ := gain_cells w a
  by_cases p : 0 < gain C x y
  · have vx : Weak C x := weak_iff.mpr (lt_of_not_ge v).le
    have wy : Weak C y := weak_iff.mpr (lt_of_not_ge w).le
    exact rise_cost u e vx wy p b.ge
  have z : gain C x y = 0 := by omega
  have h := compressed_product u e x y
  rw [b,c,z,Nat.add_zero,Nat.add_zero,Nat.mul_add,Nat.add_mul,
    Nat.mul_comm (meetLoss C x y)] at h
  have r := Nat.mul_lt_mul_of_pos_right (rare_cells v w) (shortfall_eq w).1
  by_contra n
  have f := Nat.mul_le_mul_left (bothYes C x y).ncard
    (show meetLoss C x y ≤ shortfall C y by omega)
  omega

theorem low_loss_parity (u : UnionClosed C) (e : ∅ ∈ C)
    (n : ∀ i, ¬ Abundant C i) (a : Abundant (negative C x) y)
    (l : meetLoss C x y ≤ 3) :
    (negative C x).ncard = 2 * (bothNo C x y).ncard ∧
      shortfall C y ≤ 2 ∧ ∀ z, frequency C z ≤ frequency C y := by
  have t := tie_cost u e (n x) (n y) a
  have p := (gain_cells (n y) a).1
  have q := split_no C x y
  have r := shortfall_eq (n y)
  refine ⟨by omega,by omega,fun z => ?_⟩
  have s := shortfall_eq (n z)
  omega

/-- A varying position in a common part of all 11 rows would occur
on every x-positive row and at least once more. -/
private theorem fixed_common (u : UnionClosed C)
    (n : ∀ i, ¬ Abundant C i) (m : C.ncard ≤ 2 * frequency C x + 2)
    (p : ∀ U ∈ bothYes C x y, z ∈ U)
    {S T : Set I} (s : S ∈ opposite C x y) (t : T ∈ opposite C x y)
    (b : z ∈ S) : z ∈ T := by
  by_contra q
  have l : affirmative C x ⊂ affirmative C z := by
    refine ⟨fun U h => ⟨h.1,?_⟩,fun j => s.1.2 (j (show S ∈ affirmative C z from ⟨s.1.1,b⟩)).2⟩
    have f : U ∪ T ∈ bothYes C x y := ⟨⟨u _ h.1 _ t.1.1,Or.inl h.2⟩,Or.inr t.2⟩
    exact (p _ f).resolve_right q
  have h : frequency C x < frequency C z := Set.ncard_lt_ncard l
  exact n z (show C.ncard ≤ 2 * frequency C z by omega)

/-- The same pair obstructs every x-positive probe. This argument
uses union closure twice, first on images and then on a varying entry. -/
theorem two_union_collisions (u : UnionClosed C) (n : ∀ i, ¬ Abundant C i)
    (a : Abundant (negative C x) y) (k : K ∈ C) (p : x ∈ K) :
    2 ≤ unionLoss C x y K := by
  let U := (fun S => S ∪ K) '' opposite C x y
  have l : U ⊆ bothYes C x y := by
    rintro _ ⟨S,s,rfl⟩
    exact ⟨⟨u _ s.1.1 _ k,Or.inr p⟩,Or.inl s.2⟩
  by_contra h
  change ¬ 2 ≤ (opposite C x y).ncard - U.ncard at h
  have f := Set.ncard_le_ncard l
  have b := rare_cells (n x) (n y)
  obtain ⟨c,d⟩ := gain_cells (n y) a
  have r := (shortfall_eq (n y)).1
  have e : U = bothYes C x y := Set.eq_of_subset_of_ncard_le l (by omega)
  have m : C.ncard ≤ 2 * frequency C x + 2 := by
    have q := split_yes C x y
    have t := split_no C x y
    have v := frequency_add_negative C x
    omega
  have j : Set.InjOn (fun S => S ∪ K) (opposite C x y) := by
    have g (z : I) (v : z ∈ K) (T) (t : T ∈ bothYes C x y) : z ∈ T := by
      obtain ⟨_,_,rfl⟩ := e.ge t
      exact Or.inr v
    intro S s T t w
    change S ∪ K = T ∪ K at w
    refine Set.ext fun z => ⟨fun v => ?_,fun v => ?_⟩
    · exact ((Set.ext_iff.mp w z).mp (Or.inl v)).elim id
        fun q => fixed_common u n m (g z q) s t v
    exact ((Set.ext_iff.mp w z).mpr (Or.inl v)).elim id
      fun q => fixed_common u n m (g z q) t s v
  have v : U.ncard = (opposite C x y).ncard := j.ncard_image
  omega

#print axioms unionLoss_mono
#print axioms shortfall_eq
#print axioms rare_cells
#print axioms gain_cells
#print axioms tie_cost
#print axioms low_loss_parity
#print axioms two_union_collisions

end GaloisForLFunctions.HTGeometry.Distinctions.Families
