import GaloisForLFunctions.HTGeometry.GeometricKallenLehmannResponse

/-!
# Eliminating one coefficient in a geometric Hankel form

Separate the last coefficient by completing the square. The remaining
form is the same geometric Hankel form, up to diagonal rescaling.
This gives an explicit recursion for the cost of prescribing a constant
coefficient.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section
open Polynomial
namespace Spectral
variable {a b : ℝ} {N h m i j : ℕ} {s t : ℝ[X]}

local notation "M" => geometricKallenLehmannMoment
variable {p q : ℕ → ℝ} {n r : ℕ}

/-- Squared moment norm with r coefficients. -/
def energy (s : ℕ → ℝ) (r : ℕ) (p : ℕ → ℝ) :=
  ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r, p i * p j * s (i+j)

def coupling (s : ℕ → ℝ) (r : ℕ) (p : ℕ → ℝ) :=
  ∑ i ∈ Finset.range r, p i * s (i+r)

def factor (a b : ℝ) (r i : ℕ) := (b^i-b^r)/(1-a*b^(i+r))

def strip (a b : ℝ) (r : ℕ) (p : ℕ → ℝ) (i : ℕ) := factor a b r i * p i

theorem energy_congr (s : ℕ → ℝ) (e : ∀ i < r, p i = q i) :
    energy s r p = energy s r q := by
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
    rw [e i (Finset.mem_range.mp hi),e j (Finset.mem_range.mp hj)]

theorem energy_next (s : ℕ → ℝ) (r : ℕ) (p : ℕ → ℝ) :
    energy s (r+1) p = energy s r p + 2*p r * coupling s r p + p r ^ 2 * s (r+r) := by
  unfold energy coupling
  rw [Finset.sum_range_succ]
  simp only [Finset.sum_range_succ,Finset.sum_add_distrib]
  have u : ∑ i ∈ Finset.range r, p i*p r*s (i+r) = p r * ∑ i ∈ Finset.range r, p i*s (i+r) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have v : ∑ j ∈ Finset.range r, p r*p j*s (r+j) = p r * ∑ i ∈ Finset.range r, p i*s (i+r) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm r j,mul_assoc]
  rw [u,v]
  ring

theorem elimination_identity {a x y z : ℝ}
    (e : a < 1) (h : 0 < 1-a*(x*y)) (f : 0 < 1-a*(x*z))
    (g : 0 < 1-a*(y*z)) :
    (1-a)/(1-a*(x*y)) =
      a*((x-z)/(1-a*(x*z)))*((y-z)/(1-a*(y*z)))*((1-a)/(1-a*(x*y))) +
      ((1-a)/(1-a*(x*z))) * ((1-a)/(1-a*(y*z))) / ((1-a)/(1-a*(z*z))) := by
  have hk : (1-a*(x*z))*(1-a*(y*z)) =
      a*(x-z)*(y-z)+(1-a*(x*y))*(1-a*(z*z)) := by ring
  have he := sub_pos.mpr e
  generalize 1-a*(x*y) = A at h hk ⊢
  generalize 1-a*(x*z) = B at f hk ⊢
  generalize 1-a*(y*z) = D at g hk ⊢
  generalize 1-a*(z*z) = F at hk ⊢
  generalize 1-a = l at he ⊢
  field_simp
  linear_combination hk

variable (ha : 0 < a) (hu : a < 1) (hb : 0 < b) (hv : b < 1)

include ha hu hb hv

theorem factor_pos (hi : i < r) : 0 < factor a b r i :=
  div_pos (sub_pos.mpr (pow_right_strictAnti₀ hb hv hi))
    (geometricKallenLehmannMoment_denominator_pos ha.le hu hb.le hv.le _)

theorem factors (i j r : ℕ) :
    M a b (i+j) =
      a*factor a b r i*factor a b r j*M a b (i+j) +
      M a b (i+r)*M a b (j+r)/M a b (r+r) := by
  have H (i j : ℕ) : 0 < 1-a*(b^i*b^j) := by
    rw [← pow_add]
    exact geometricKallenLehmannMoment_denominator_pos ha.le hu hb.le hv.le _
  simp only [factor,geometricKallenLehmannMoment,pow_add]
  exact elimination_identity hu (H i j) (H i r) (H j r)

theorem separate (r : ℕ) (p : ℕ → ℝ) :
    energy (M a b) r p =
      a*energy (M a b) r (strip a b r p) + coupling (M a b) r p ^ 2 / M a b (r+r) := by
  unfold energy coupling
  rw [sq,Finset.sum_mul_sum,Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [factors ha hu hb hv i j r]
  unfold strip
  ring

theorem eliminate (r : ℕ) (p : ℕ → ℝ) :
    energy (M a b) (r+1) p =
      a*energy (M a b) r (strip a b r p) +
        (coupling (M a b) r p + p r * M a b (r+r))^2 / M a b (r+r) := by
  rw [energy_next,separate ha hu hb hv r p]
  have hn := (geometricKallenLehmannMoment_pos ha.le hu hb.le hv.le (r+r)).ne'
  field_simp
  ring

end Spectral

end
end HTGeometry.ConstraintRelativity.ThreeBranches
