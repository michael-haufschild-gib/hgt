import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.Supports.Correlation
import Mathlib.Algebra.Order.Chebyshev

/-! # Signed exterior correlations between subsets with equal labels -/

open Finset
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.MatchedCharges
noncomputable section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Sum over equal-label pairs that differ on more than the prescribed number of levels. -/
def matched (F : Finset (Finset I)) (label : Finset I → J) (a : Finset I → ℂ) (r : ℕ) : ℝ :=
  ∑ j, farCorrelation (F.filter fun S => label S=j) a r

/-- Cauchy–Schwarz costs one factor of the label count. The combined
Hamming-ball correction counts each source subset only once. -/
theorem fiber_floor (F : Finset (Finset I)) (label : Finset I → J) (a : Finset I → ℂ)
    (ha : ∀ S∈F, ‖a S‖≤1) (r : ℕ) :
    ‖∑ S ∈ F, a S‖^2 ≤ (Fintype.card J:ℝ)*
      (matched F label a r+(F.card:ℝ)*(2^r*(3/2)^Fintype.card I)) := by
  let U (j : J) := F.filter fun S => label S=j
  let b (j : J) := ∑ S ∈ U j, a S
  let A : ℝ := 2^r*(3/2)^Fintype.card I
  have hmap : (F : Set (Finset I)).MapsTo label (univ : Finset J) := fun _ _ => mem_univ _
  have hb : ∑ j, b j=∑ S ∈ F, a S := sum_fiberwise_of_maps_to hmap a
  have hcard : (∑ j, ((U j).card:ℝ))=(F.card:ℝ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      (sum_fiberwise_of_maps_to hmap (fun _ => (1:ℝ)))
  have hr (j : J) : ‖b j‖^2 ≤ farCorrelation (U j) a r+((U j).card:ℝ)*A := by
    exact sub_le_iff_le_add.mp (far_correlation_floor (U j) a
      (fun S hS => ha S (mem_filter.mp hS).1) r)
  have hsum := sum_le_sum (fun j (_ : j∈(univ:Finset J)) => hr j)
  rw [sum_add_distrib,←sum_mul,hcard] at hsum
  have hcs := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun j => ‖b j‖)
  rw [card_univ] at hcs
  rw [←hb]
  exact ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ b) 2).trans hcs).trans
    (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))

#print axioms fiber_floor
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.MatchedCharges
