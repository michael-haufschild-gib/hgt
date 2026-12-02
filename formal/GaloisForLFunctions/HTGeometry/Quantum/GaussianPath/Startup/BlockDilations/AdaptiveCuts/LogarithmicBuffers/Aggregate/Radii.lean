import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.SubsetPrices

/-! # Uniform failure cost and total energy for rank-dependent bond radii -/

open Finset Real
namespace GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
noncomputable section

/-- Enlarge the test box for a smaller exceptional set of buffers. -/
def subsetRadius (w : ℝ) (q r : ℕ) := w*sqrt (sqrt ((q:ℝ)/r))

private theorem root_fourth {x : ℝ} (hx : 0≤x) : (sqrt (sqrt x))^4=x := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt (sqrt_nonneg x),sq_sqrt hx]

/-- The ninth power of the box side compensates for every reduction in
the number of tested buffers. The largest radius is bounded at rank one. -/
theorem subsetRadius_tail {f w : ℝ} (hf : 0≤f) (hw : 0≤w) {q r N : ℕ}
    (hr : 0<r) (hrq : r≤q) (hmax : w*sqrt (sqrt (q:ℝ))≤1) :
    subsetRadius w q r∈Set.Icc (0:ℝ) 1 ∧
      (q:ℝ)*N*(2*f*w)^9≤(r:ℝ)*N*(2*f*subsetRadius w q r)^9 := by
  have hr' : 0<(r:ℝ) := Nat.cast_pos.mpr hr
  let x := (q:ℝ)/r
  let y := sqrt (sqrt x)
  have h₁ : 1≤x := (one_le_div hr').mpr (Nat.cast_le.mpr hrq)
  have hy : 1≤y := by
    dsimp only [y]
    simpa using sqrt_le_sqrt (sqrt_le_sqrt h₁)
  have hy₄ : y^4=x := root_fourth (zero_le_one.trans h₁)
  have hxr : x*r=(q:ℝ) := div_mul_cancel₀ _ hr'.ne'
  have hr₁ : 1≤(r:ℝ) := by exact_mod_cast hr
  refine ⟨⟨mul_nonneg hw (sqrt_nonneg _),(mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (sqrt_le_sqrt (div_le_self (Nat.cast_nonneg q) hr₁))) hw).trans hmax⟩,?_⟩
  have hdeg : y^4≤y^9 := pow_le_pow_right₀ hy (by decide)
  have hscale : (q:ℝ)≤r*y^9 := by
    rw [←hxr,mul_comm,←hy₄]
    exact mul_le_mul_of_nonneg_left hdeg hr'.le
  change _≤(r:ℝ)*N*(2*f*(w*y))^9
  calc
    _ ≤ (r*y^9)*N*(2*f*w)^9 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg _)) (pow_nonneg (by positivity) _)
    _ = _ := by ring

/-- One successful box in every nonempty subset bounds the sum of all
least bond energies, at twice the energy of a rank-one average. -/
theorem subsetRadius_total {I : Type*} [DecidableEq I] (S : Finset I) (v : I→ℝ) (w : ℝ)
    (h : ∀ T⊆S, T.Nonempty → ∃ i∈T, v i≤9*(subsetRadius w S.card T.card)^2) :
    ∑ i∈S, v i≤18*S.card*w^2 := by
  let B := 9*w^2*sqrt (S.card:ℝ)
  have hsum := sum_of_subset_prices S v (B:=B) (by dsimp only [B]; positivity) fun T hT hn => by
    obtain ⟨i,hi,hv⟩ := h T hT hn
    refine ⟨i,hi,hv.trans_eq ?_⟩
    rw [subsetRadius,mul_pow,sq_sqrt (sqrt_nonneg _),sqrt_div (Nat.cast_nonneg _)]
    dsimp only [B]
    ring
  apply hsum.trans_eq
  dsimp only [B]
  nlinarith only [congrArg (fun u : ℝ => w^2*u) (sq_sqrt (Nat.cast_nonneg S.card))]

#print axioms subsetRadius_total
end
end GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
