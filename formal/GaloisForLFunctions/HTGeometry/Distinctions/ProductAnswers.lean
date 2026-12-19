import GaloisForLFunctions.HTGeometry.Distinctions.CoinCoordinates

/-!
# Products on arbitrary answer classes

The mass of a partial assignment is the product of the
one-place answer weights, with the two orientations at a place
summing to one.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Erasures

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] [CommRing R] {w v μ ν : Set I → R}
  {p q : (Set I → R) → Set I → R} {F : Set I → (Set I → R) → Set I → R}

def factorAt (q : I → R) (T : Set I) (i : I) := if i ∈ T then q i else 1 - q i

theorem at_one (m : moment μ ∅ = 1) (i : I) (T : Set I) :
    mass μ {i} T = factorAt (rate μ) T i := by
  unfold factorAt rate
  by_cases h : i ∈ T
  · rw [if_pos h]
    have u : block entry {i} T ∪ block entry {i} ∅ = block entry ∅ (∅ : Set I) := by
      ext S
      simp [match_iff,h]
      exact Classical.em _
    have d : Disjoint (block entry {i} T) (block entry {i} ∅) := by
      apply Set.disjoint_left.mpr
      intro S a b
      exact (match_iff.mp b i rfl).mp ((match_iff.mp a i rfl).mpr h)
    rw [eq_sub_iff_add_eq,mass,moment,← total_union _ d,u]
    exact m
  rw [if_neg h,sub_sub_cancel]
  have e : block entry {i} T = block entry {i} ∅ := by ext S; simp [match_iff,h]
  rw [mass,e]; rfl

theorem Factors.pattern (a : Factors μ) (m : moment μ ∅ = 1) (A T : Set I) :
    mass μ A T = ∏ i ∈ sites A, factorAt (rate μ) T i := by
  rw [a.expand m]
  exact Finset.prod_congr rfl fun i _ => at_one m i T

theorem coin_value (q : I → R) (T : Set I) :
    coins q T = ∏ i, factorAt q T i := by
  rw [← mass_full (coins q),(coins_factor q).pattern (coin_unit q),all_sites,coin_rate]

variable [LinearOrder R] [IsStrictOrderedRing R]

def Rates (q : I → R) := ∀ i, 0 ≤ q i ∧ q i ≤ 1

theorem valid_rates (t : Positive μ) (m : moment μ ∅ = 1) : Rates (rate μ) := by
  intro i
  have r := t.interval {i}
  rw [m] at r
  exact ⟨sub_nonneg.mpr r.2,sub_le_self _ r.1⟩

theorem coins_positive {q : I → R} (t : Rates q) : Positive (coins q) := by
  intro T
  rw [coin_value]
  apply Finset.prod_nonneg
  intro i _
  unfold factorAt
  split
  · exact (t _).1
  exact sub_nonneg.mpr (t _).2

theorem coins_positive_iff (q : I → R) : Positive (coins q) ↔ Rates q :=
  ⟨fun h => coin_rate q ▸ valid_rates h (coin_unit q),coins_positive⟩

theorem occupied_iff {q : I → R} : coins q S ≠ 0 ↔ ∀ i, factorAt q S i ≠ 0 := by
  rw [coin_value,Ne,Finset.prod_eq_zero_iff]
  simp

#print axioms at_one
#print axioms Factors.pattern
#print axioms coin_value
#print axioms valid_rates
#print axioms coins_positive
#print axioms coins_positive_iff
#print axioms occupied_iff

end Erasures

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
