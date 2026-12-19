import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.PriorMargin

/-!
# A sharp two-test calibration

Take probabilities (0,1/2,1/2) and (1/2,0,1/2). The most robust pair
of priors is 1/3 and 2/3. Every information-losing merger gains at least
1/6 on one test. At error 1/12 even all priors admit a misleading record.
-/

open scoped Classical NNReal
open MeasureTheory Set
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Calibration

open PriorFibres PriorPair PriorMargin

def P := ThreePoint.law 0 1
def Q := ThreePoint.law 1 0

instance probP : IsProbabilityMeasure P := ThreePoint.probability zero_le_one le_rfl
instance probQ : IsProbabilityMeasure Q := ThreePoint.probability le_rfl zero_le_one

def tests : Finset ℝ≥0 := {1/3, 2/3}

private theorem cases3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private theorem h02 : (0 : Fin 3) ≠ 2 := by decide
private theorem h12 : (1 : Fin 3) ≠ 2 := by decide
private theorem h20 : (2 : Fin 3) ≠ 0 := by decide
private theorem h21 : (2 : Fin 3) ≠ 1 := by decide

private theorem masses (i : Fin 3) :
    mass P Q i = if i = 2 then 1 else 1/2 := by
  rcases cases3 i with rfl | rfl | rfl <;>
    norm_num [mass, P, Q, ThreePoint.law, measureReal_def, Pi.single_apply, h02, h12, h21, h20]

private theorem active (i : Fin 3) : Active P Q i := by
  change 0 < mass P Q i
  rw [masses]
  split <;> norm_num

private theorem values (i : Fin 3) :
    posterior P Q i = if i = 0 then 0 else if i = 1 then 1 else 1/2 := by
  apply NNReal.eq
  rcases cases3 i with rfl | rfl | rfl <;>
    norm_num [posterior, P, Q, ThreePoint.law, measureReal_def, Pi.single_apply, h02, h12, h21, h20]

theorem counts : (levels P Q).card = 3 ∧ tests.card = 2 := by
  have k : levels P Q = {0, 1, 1/2} := by
    ext a
    rw [mem_levels]
    constructor
    · rintro ⟨x, _, rfl⟩
      rw [values]
      split
      · simp
      split <;> simp
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact ⟨0, active _, by rw [values, if_pos rfl]⟩
    · exact ⟨1, active _, by rw [values, if_neg (by decide), if_pos rfl]⟩
    exact ⟨2, active _, by rw [values, if_neg (by decide), if_neg (by decide)]⟩
  rw [k, Finset.card_insert_of_notMem (by norm_num : (0 : ℝ≥0) ∉ ({1, 1/2} : Finset ℝ≥0)),
    Finset.card_pair (by norm_num), tests, Finset.card_pair (by norm_num)]
  exact ⟨rfl, rfl⟩

theorem placement : Fits P Q (1/6) tests := by
  intro x y k
  have e := k.2.2
  simp only [masses, values] at e ⊢
  rcases cases3 x with rfl | rfl | rfl <;> rcases cases3 y with rfl | rfl | rfl <;>
    norm_num [h20, h21] at e
  · exact ⟨1/3, by simp [tests], by norm_num [h02, h12]⟩
  · exact ⟨1/3, by simp [tests], by norm_num [h02, h20, h21]⟩
  exact ⟨2/3, by simp [tests], by norm_num [h20, h21, h12]⟩

theorem witness : InOrder P Q 0 2 := by
  exact ⟨active _, active _, by rw [values, values]; norm_num [h20, h21]⟩

theorem height : peak P Q 0 2 = 1/6 := by
  rw [peak, values, values, masses, masses]
  norm_num [h20, h21, h02]

theorem ambiguity : ∀ T, Ambiguous (joinPair 0 2) P Q (1/12) T := by
  intro T
  have h := pair_ambiguous witness T
  rw [height, show (1/6 : ℝ)/2 = 1/12 by norm_num] at h
  exact h

#print axioms counts
#print axioms placement
#print axioms ambiguity

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Calibration
