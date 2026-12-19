import GaloisForLFunctions.HTGeometry.Distinctions.ThreeFacets

/-!
# The exact end of the first interval without new relations

One missing interaction gives a cyclic group of relations. With a spare
site any positive interaction order admits the three-facet example.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Physics

open Finset Contrast Contrast.Gap

variable {V U X : Type*} [DecidableEq V] [Fintype V]
  {c d : Finset V → ℝ} {K : Finset (Finset V)}
  {z : Finset V → ℤ} {k m n : ℕ} {s t : Finset V}


/-- Scaling a hidden difference scales its height by the unsigned factor. -/
theorem hidden_scale (h : hidden V k z) (a : ℤ) :
    hidden V k (a • z) ∧ spectralCharacterPositiveMass (a • z) =
      a.natAbs * spectralCharacterPositiveMass z := by
  have hh : hidden V k (a • z) := hidden_iff.mpr fun t g => by
    rw [tally_times,hidden_iff.mp h _ g,mul_zero]
  refine ⟨hh,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_⟩
  rw [← variation_balanced (hidden_balanced hh),mul_left_comm,
    ← variation_balanced (hidden_balanced h),mul_sum]
  exact sum_congr rfl fun x _ => by simp [Int.natAbs_mul]

/-- With no spare site the full cube is the sole source of relations. -/
theorem one_direction (e : Fintype.card V = k+1) :
    hidden V k z ↔ ∃ a : ℤ, z = a • contrast univ := by
  constructor
  · intro h
    let a := tally id z univ * (-1)^Fintype.card V
    refine ⟨a, sub_eq_zero.mp (all_tallies_zero ?_)⟩
    intro t
    rw [tally_minus,tally_times,tally_contrast,sub_eq_zero]
    by_cases ht : t = univ
    · subst t
      rw [if_pos rfl,card_univ]
      unfold a
      rw [mul_assoc,← mul_pow]
      simp
    have s := (card_lt_iff_ne_univ t).mpr ht
    rw [if_neg ht, mul_zero]
    exact hidden_iff.mp h t (by omega)
  rintro ⟨a,rfl⟩
  exact (hidden_scale (vanish_contrast (by rw [card_univ,e]; omega)) a).1

/-- Every multiple of the first height occurs. -/
theorem every_multiple (h : k < Fintype.card V) (m : ℕ) :
    ∃ z, hidden V k z ∧ spectralCharacterPositiveMass z = m * 2^k := by
  obtain ⟨s,hs⟩ := powersetCard_nonempty.mpr
    (show k+1 ≤ (univ : Finset V).card by rwa [card_univ])
  have e := (mem_powersetCard.mp hs).2
  obtain ⟨a,b⟩ := hidden_scale (vanish_contrast (s := s) (k := k) (by omega)) (m : ℤ)
  refine ⟨_,a,b.trans ?_⟩
  rw [contrast_mass (card_pos.mp (by omega)),e,Nat.add_sub_cancel,Int.natAbs_natCast]

theorem no_direction (h : Fintype.card V ≤ k) : hidden V k z ↔ z = 0 := by
  refine ⟨fun t => all_tallies_zero fun s => hidden_iff.mp t _ (card_le_univ s |>.trans h),?_⟩
  rintro rfl
  exact hidden_iff.mpr fun t _ => by simp [tally]

theorem heights_in_one_direction (e : Fintype.card V = k+1) :
    (∃ z, hidden V k z ∧ spectralCharacterPositiveMass z = m) ↔ 2^k ∣ m := by
  constructor
  · rintro ⟨z,h,rfl⟩
    obtain ⟨a,rfl⟩ := (one_direction e).mp h
    have l : k < (univ : Finset V).card := by rw [card_univ,e]; omega
    rw [(hidden_scale (vanish_contrast l) a).2,contrast_mass (card_pos.mp (by omega)),
      card_univ,e,Nat.add_sub_cancel,mul_comm]
    exact dvd_mul_right _ _
  rintro ⟨a,rfl⟩
  rw [mul_comm]
  exact every_multiple (by omega) a

/-- Earliest order admitting a character absent at the first excess. -/
def nextOrder (N k : ℕ) : ℕ :=
  if N = k+1 ∨ k = 0 then 2 * 2^k else 3 * 2^(k-1)

theorem sharp_plateau (h : k < Fintype.card V) :
    (∃ z, hidden V k z ∧ 2^k < spectralCharacterPositiveMass z ∧
      spectralCharacterPositiveMass z ≤ m) ↔ nextOrder (Fintype.card V) k ≤ m := by
  have pos := Nat.two_pow_pos k
  unfold nextOrder
  split
  next a =>
    constructor
    · rintro ⟨z,g,l,b⟩
      rcases a with a|rfl
      · obtain ⟨i,e⟩ := (heights_in_one_direction a).mp ⟨z,g,rfl⟩
        have u : 2 ≤ i := by
          by_contra! n
          have q := Nat.mul_le_mul_left (2^k) (show i ≤ 1 by omega)
          rw [mul_one] at q
          omega
        rw [mul_comm]
        exact ((Nat.mul_le_mul_left _ u).trans_eq e.symm).trans b
      rw [pow_zero] at l ⊢
      omega
    intro a
    obtain ⟨z,g,e⟩ := every_multiple h 2
    exact ⟨z,g,by omega,by omega⟩
  next a =>
    obtain _|k := k
    · exact (a (.inr rfl)).elim
    rw [Nat.add_sub_cancel,pow_succ]
    constructor
    · rintro ⟨z,g,l,b⟩
      have p := collision_gap g (by
        intro e
        rw [e] at l
        simp [spectralCharacterPositiveMass] at l)
      rw [pow_succ] at p
      omega
    intro a'
    have n := not_or.mp a
    obtain ⟨z,g,e⟩ := second_example (V := V) (k := k) (by omega)
    rw [pow_succ] at pos
    exact ⟨z,g,by omega,by omega⟩

/-- Exact endpoint of the entire first plateau in labelled resonance data. -/
theorem exact_plateau (h : k < Fintype.card V) (hc : LinearIndependent ℚ c) (l : 2^k ≤ m) :
    ResolvedReplicaDetects (energy (through V k) c) m =
      ResolvedReplicaDetects (energy (through V k) c) (2^k) ↔
      m < nextOrder (Fintype.card V) k := by
  constructor
  · intro e
    by_contra! g
    obtain ⟨z,a,b,d⟩ := (sharp_plateau h).mpr g
    have u := (height_test hc).mpr ⟨a,d⟩
    rw [e] at u
    exact b.not_ge ((height_test hc).mp u).2
  intro r
  funext z
  apply propext
  rw [height_test hc,height_test hc]
  refine and_congr_right fun a => ⟨fun b => le_of_not_gt fun g => ?_,fun b => b.trans l⟩
  exact r.not_ge ((sharp_plateau h).mp ⟨z,a,g,b⟩)

#print axioms hidden_scale
#print axioms one_direction
#print axioms every_multiple
#print axioms no_direction
#print axioms heights_in_one_direction
#print axioms sharp_plateau
#print axioms exact_plateau

end Physics

end GaloisForLFunctions.HTGeometry.Distinctions
