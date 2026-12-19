import GaloisForLFunctions.HTGeometry.ConstraintRelativity.EndpointCost

/-!
# Two endpoint readings of the extremal polynomial

Normalize the constant coefficient to one. Successively removing
the last squared residual gives a polynomial orthogonal to every
positive power through its degree. The value at one changes by an
explicit negative factor at each step. This second endpoint controls
the odd truncations of the moment problem.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section
open Polynomial
namespace Spectral
variable {a b : ℝ} {N h m i j : ℕ} {s t : ℝ[X]}

local notation "M" => geometricKallenLehmannMoment
variable {p q : ℕ → ℝ} {n r : ℕ}

def row (a b : ℝ) (r : ℕ) (p : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ Finset.range r, p i * M a b (i+j)

def total (r : ℕ) (p : ℕ → ℝ) := ∑ i ∈ Finset.range r, p i

def crossing (a b : ℝ) (r : ℕ) := a*b^r*factor a b r 0

theorem endpoint_identity {a x y : ℝ} (e : a < 1) (u : 0 < 1-a*(x*y)) :
    1-((1-a)/(1-a*(x*y)))/((1-a)/(1-a*(y*y))) =
      -(a*y)*((x-y)/(1-a*(x*y))) := by
  have he := sub_pos.mpr e
  have h : (1-a*(x*y))-(1-a*(y*y)) = -(a*y)*(x-y) := by ring
  generalize 1-a*(x*y) = A at u h ⊢
  generalize 1-a*(y*y) = D at h ⊢
  generalize 1-a = z at he ⊢
  field_simp
  linear_combination h

variable (ha : 0 < a) (hu : a < 1) (hb : 0 < b) (hv : b < 1)

include ha hu hb hv

theorem row_reduction (e : row a b (r+1) p r = 0) (j : ℕ) :
    row a b (r+1) p j = a*factor a b r j * row a b r (strip a b r p) j := by
  have hn := (geometricKallenLehmannMoment_pos ha.le hu hb.le hv.le (r+r)).ne'
  calc
    _ = row a b (r+1) p j - row a b (r+1) p r * M a b (j+r) / M a b (r+r) := by
      rw [e,zero_mul,zero_div,sub_zero]
    _ = _ := by
      unfold row
      rw [Finset.sum_mul,Finset.sum_div,← Finset.sum_sub_distrib,Finset.sum_range_succ,
        Nat.add_comm r j,mul_right_comm (p r),mul_div_cancel_right₀ _ hn,sub_self,add_zero,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs =>
        lhs
        rhs
        rw [factors ha hu hb hv i j r]
      unfold strip
      ring

theorem endpoint_reduction (e : row a b (r+1) p r = 0) :
    total (r+1) p = -(a*b^r)*total r (strip a b r p) := by
  have hn := (geometricKallenLehmannMoment_pos ha.le hu hb.le hv.le (r+r)).ne'
  have H (i j : ℕ) : 0 < 1-a*(b^i*b^j) := by
    rw [← pow_add]
    exact geometricKallenLehmannMoment_denominator_pos ha.le hu hb.le hv.le _
  calc
    _ = total (r+1) p - row a b (r+1) p r / M a b (r+r) := by rw [e,zero_div,sub_zero]
    _ = _ := by
      unfold total row
      rw [Finset.sum_div,← Finset.sum_sub_distrib,Finset.sum_range_succ,
        mul_div_cancel_right₀ _ hn,sub_self,add_zero,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : 1-M a b (i+r)/M a b (r+r) = -(a*b^r)*factor a b r i := by
        simp only [factor,geometricKallenLehmannMoment,pow_add]
        exact endpoint_identity hu (H i r)
      rw [strip]
      linear_combination p i * hi

def OrthogonalAt (a b : ℝ) (n : ℕ) (p : ℕ → ℝ) :=
  p 0 = 1 ∧ row a b (n+1) p 0 = price a b n ∧
    ∀ j, 0 < j → j ≤ n → row a b (n+1) p j = 0

theorem next_polynomial (hp : OrthogonalAt a b n p) :
    ∃ q, OrthogonalAt a b (n+1) q ∧ total (n+2) q = -crossing a b (n+1)*total (n+1) p := by
  let r := n+1
  let v (i : ℕ) := factor a b r 0 * p i
  obtain ⟨q,f,g⟩ := undo ha hu hb hv r v
  have eq : row a b (r+1) q r = 0 := by
    rw [row,Finset.sum_range_succ]
    exact g
  have red (j) : row a b (r+1) q j =
      a*factor a b r j*(factor a b r 0 * row a b r p j) := by
    rw [row_reduction ha hu hb hv eq]
    apply congrArg (a*factor a b r j * ·)
    unfold row
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by
      rw [f i (Finset.mem_range.mp hi)]
      exact mul_assoc _ _ _
  refine ⟨q,⟨?_,?_,?_⟩,?_⟩
  · have h := f 0 (Nat.succ_pos _)
    unfold v at h
    rw [strip,hp.1,mul_right_inj' (factor_pos ha hu hb hv (Nat.succ_pos n)).ne'] at h
    exact h
  · change row a b (r+1) q 0 = _
    rw [red,show row a b r p 0 = _ from hp.2.1,price]
    unfold r
    ring
  · intro j hj hj'
    rcases hj'.eq_or_lt with h|h
    · subst j
      exact eq
    have hz : row a b r p j = 0 := hp.2.2 _ hj (by omega)
    rw [red,hz,mul_zero,mul_zero]
  have ht : total r (strip a b r q) = factor a b r 0 * total r p := by
    rw [total,total,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => f i (Finset.mem_range.mp hi)
  rw [endpoint_reduction ha hu hb hv eq,ht,crossing]
  unfold r
  ring

theorem adjacent (n : ℕ) :
    ∃ p q, OrthogonalAt a b n p ∧ OrthogonalAt a b (n+1) q ∧
      total (n+2) q = -crossing a b (n+1)*total (n+1) p := by
  have h : ∃ p, OrthogonalAt a b n p := by
    induction n with
    | zero =>
      refine ⟨fun _ => 1,rfl,?_,fun _ h k => by omega⟩
      simp [price,row,geometricKallenLehmannMoment,div_self (sub_pos.mpr hu).ne']
    | succ n ih =>
      obtain ⟨p,hp⟩ := ih
      obtain ⟨q,hq,_⟩ := next_polynomial ha hu hb hv hp
      exact ⟨q,hq⟩
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq,e⟩ := next_polynomial ha hu hb hv hp
  exact ⟨p,q,hp,hq,e⟩

end Spectral

end
end HTGeometry.ConstraintRelativity.ThreeBranches
