import GaloisForLFunctions.HTGeometry.ConstraintRelativity.StochasticControl
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.EndpointCost

/-!
# When a positive intervention ceases to produce positive moments

A family of strictly positive stochastic channels has two independent
tests of positivity. The finite Hankel test at degree n is passed
exactly when the negative adjustment at zero fits the endpoint price.
Any prescribed degree can be the first failure, with every prior
test having a strict margin at constant coefficient one.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section
open Polynomial
namespace Spectral
variable {a b : ℝ} {N h m i j : ℕ} {s t : ℝ[X]}

local notation "M" => geometricKallenLehmannMoment
variable {p q : ℕ → ℝ} {n r : ℕ}

variable {c : ℝ}

/-- The degree-n test on a sequence is the sign of the quadratic
form of its first n+1 by n+1 Hankel matrix. -/
def PositiveAt (s : ℕ → ℝ) (n : ℕ) := ∀ p, 0 ≤ energy s (n+1) p

def margin (a b c : ℝ) (n : ℕ) := 1-c+c*price a b n

theorem perturb (hu : a < 1) (b c : ℝ) (n : ℕ) (p : ℕ → ℝ) :
    energy (response a b c) (n+1) p =
      (1-c)*p 0^2 + c*energy (M a b) (n+1) p := by
  have diff (i j : ℕ) : p i * p j * response a b c (i+j) =
      (if i = 0 then (if j = 0 then (1-c)*p 0^2 else 0) else 0) +
      c*(p i * p j * M a b (i+j)) := by
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j
        simp only [response,geometricKallenLehmannMoment,zero_add,if_true,pow_zero,mul_one,
          div_self (sub_pos.mpr hu).ne']
        ring
      simp only [zero_add,response,if_true,if_neg hj]
      ring
    simp only [response,if_neg hi,if_neg (show i+j ≠ 0 by omega),zero_add]
    ring
  simp only [energy,diff,Finset.sum_add_distrib,← Finset.mul_sum]
  simp [Finset.sum_ite_irrel]

variable (ha : 0 < a) (hu : a < 1) (hb : 0 < b) (hv : b < 1)

include ha hu hb hv

theorem sharp_margin (hc : 0 ≤ c) (n : ℕ) :
    (∀ p, margin a b c n * p 0^2 ≤ energy (response a b c) (n+1) p) ∧
      ∃ p, p 0 = 1 ∧ energy (response a b c) (n+1) p = margin a b c n := by
  constructor
  · intro p
    rw [perturb hu,margin,add_mul,mul_assoc c]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (lower ha hu hb hv _ _) hc)
  obtain ⟨p,hp,h⟩ := minimum ha hu hb hv n 1
  refine ⟨p,hp,?_⟩
  rw [perturb hu,hp,h,one_pow,mul_one,mul_one,margin]

theorem positive_iff (hc : 0 ≤ c) (n : ℕ) :
    PositiveAt (response a b c) n ↔ 0 ≤ margin a b c n := by
  obtain ⟨e,p,_,hp⟩ := sharp_margin ha hu hb hv hc n
  exact ⟨fun h => (h p).trans_eq hp,
    fun h p => (mul_nonneg h (sq_nonneg _)).trans (e p)⟩

theorem every_degree (hc : 0 ≤ c) :
    (∀ n, PositiveAt (response a b c) n) ↔ c ≤ 1 := by
  constructor
  · intro h
    by_contra! ht
    have hc' : 0 < c := lt_trans one_pos ht
    obtain ⟨n,hn⟩ := vanishes_below ha hu hb hv (div_pos (sub_pos.mpr ht) hc')
    have f := (positive_iff ha hu hb hv hc n).mp (h n)
    rw [lt_div_iff₀ hc',mul_comm] at hn
    unfold margin at f
    linarith
  intro h n
  exact (positive_iff ha hu hb hv hc n).mpr
    (add_nonneg (sub_nonneg.mpr h) (mul_nonneg hc (price_pos ha hu hb hv n).le))

/-- The common initial matrix can be fixed once for all degrees.
Set c so its mass deficit lies strictly between successive prices. -/
theorem first_failure (hs : a ≤ 1/2) (n : ℕ) :
    ∃ c : ℝ, 1 < c ∧ c < 2 ∧
      (∀ j ≤ n, 0 < margin a b c j ∧ PositiveAt (response a b c) j) ∧
      (∃ p, p 0 = 1 ∧ energy (response a b c) (n+2) p < 0) ∧
      ∀ j, PositiveAt (response a b c) j ↔ j ≤ n := by
  have hmono := falls ha hu hb hv
  have hin : price a b (n+1) < min (1/2) (price a b n) := by
    refine lt_min ?_ (hmono (Nat.lt_succ_self n))
    have e := price_step ha hu hb hv 0
    rw [show price a b 0 = 1 by rw [price],mul_one] at e
    exact (hmono.antitone (Nat.succ_le_succ (Nat.zero_le n))).trans_lt (e.trans_le hs)
  obtain ⟨z,hz,hz'⟩ := exists_between hin
  have hpos := (price_pos ha hu hb hv _).trans hz
  have hz₁ := hz'.trans_le (min_le_left _ _)
  have hz₂ := hz'.trans_le (min_le_right _ _)
  let c := 1/(1-z)
  have hden : 0 < 1-z := by linarith
  have hc : 1 < c := (lt_div_iff₀ hden).mpr (by linarith)
  have hlt : c < 2 := (div_lt_iff₀ hden).mpr (by linarith)
  have hc' := one_pos.trans hc
  have e (j) : margin a b c j = c*(price a b j-z) := by
    have h := div_mul_cancel₀ (1 : ℝ) hden.ne'
    change c * (1-z) = 1 at h
    unfold margin
    linear_combination -h
  have hpass (j) (hj : j ≤ n) : 0 < margin a b c j := by
    rw [e]
    exact mul_pos hc' (sub_pos.mpr (hz₂.trans_le (hmono.antitone hj)))
  have hfail (j) (hj : n+1 ≤ j) : margin a b c j < 0 := by
    rw [e]
    exact mul_neg_of_pos_of_neg hc' (sub_neg.mpr ((hmono.antitone hj).trans_lt hz))
  obtain ⟨_,p,hp,he⟩ := sharp_margin ha hu hb hv hc'.le (n+1)
  refine ⟨c,hc,hlt,fun j h => ⟨hpass j h,(positive_iff ha hu hb hv hc'.le j).mpr
    (hpass j h).le⟩,⟨p,hp,he.trans_lt (hfail _ le_rfl)⟩,fun j => ?_⟩
  rw [positive_iff ha hu hb hv hc'.le]
  exact ⟨fun h => le_of_not_gt fun k => (hfail j k).not_ge h,fun h => (hpass _ h).le⟩

end Spectral

end
end HTGeometry.ConstraintRelativity.ThreeBranches
