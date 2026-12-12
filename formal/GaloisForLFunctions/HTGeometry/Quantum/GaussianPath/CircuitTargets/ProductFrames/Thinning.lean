import GaloisForLFunctions.HTGeometry.FiniteHorizonCStarPerturbationLaw
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Order.Floor.Ring

/-! # Replacing a small rotation by identity or a larger power

For a real linear score dominated by the norm, charge α² per retained
factor. Comparing a unitary with the chord from identity to its m-th
power gives a choice between the two endpoints. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ProductFrames
noncomputable section

def weight (α x : ℝ) := min 1 (x/α)

theorem weight_le (α x : ℝ) : weight α x ≤ 1 := min_le_left ..

theorem weight_nn {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) : 0 ≤ weight α x :=
  le_min zero_le_one (div_nonneg hx hα.le)

variable {A : Type*} [CStarAlgebra A]

theorem chord {X : A} (hX : X ∈ unitary A) (n : ℕ) :
    ‖1 + (n:ℝ) • (X-1) - X^n‖ ≤ (n:ℝ)*((n:ℝ)-1)*‖X-1‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ‖1-X^n‖ ≤ (n:ℝ)*‖X-1‖ := by
      rw [norm_sub_rev]
      simpa only [one_pow] using unitary_pow_norm_sub_pow_le X 1 hX (one_mem _) n
    have he : 1 + ((n:ℝ)+1) • (X-1) - X^(n+1) =
        (1 + (n:ℝ) • (X-1) - X^n) + (1-X^n)*(X-1) := by
      rw [add_smul,one_smul,pow_succ,sub_mul,one_mul,mul_sub,mul_one]
      abel
    rw [Nat.cast_add,Nat.cast_one,he]
    refine (norm_add_le _ _).trans ((add_le_add ih ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _)))).trans ?_)
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg ‖X-1‖)]

/-- One of two powers has enough score to pay for its own gate. -/
theorem choose_power {X : A} (hX : X ∈ unitary A) (L : A →ₗ[ℝ] ℝ)
    (hL : ∀ Y, L Y ≤ ‖Y‖) {α : ℝ} (hα : 0 < α) :
    L X ≤ L 1 + 2*α^2 * weight α ‖X-1‖ ∨
      ∃ m : ℕ, L X + α^2 ≤ L (X^m) + 2*α^2 * weight α ‖X-1‖ := by
  let x := ‖X-1‖
  rcases (norm_nonneg (X-1)).eq_or_lt with hx|hx
  · left
    have he := sub_eq_zero.mp (norm_eq_zero.mp hx.symm)
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (weight_nn hα (norm_nonneg _)))
  change 0 < x at hx
  rcases le_total α x with h|h
  · refine Or.inr ⟨1,?_⟩
    rw [pow_one,weight,min_eq_left ((one_le_div hα).mpr h)]
    linarith only [sq_nonneg α]
  have he : 2*α^2 * weight α ‖X-1‖ = 2*α*x := by
    rw [weight,min_eq_right ((div_le_one hα).mpr h)]
    change 2*α^2*(x/α) = _
    field_simp
  rw [he]
  let n := ⌊α/x⌋₊
  let m := n+1
  have hlo : (n:ℝ)*x ≤ α := (le_div_iff₀ hx).mp (Nat.floor_le (by positivity))
  have hhi : α ≤ (m:ℝ)*x := by
    rw [show (m:ℝ) = (n:ℝ)+1 by simp [m]]
    exact ((div_lt_iff₀ hx).mp (Nat.lt_floor_add_one (α/x))).le
  have hr : (m:ℝ)*((m:ℝ)-1)*x^2 ≤ (m:ℝ)*α*x := by
    have hm : (m:ℝ)-1 = n := by simp [m]
    rw [hm]
    exact le_trans (le_of_eq (by ring : (m:ℝ)*n*x^2 = (m:ℝ)*((n:ℝ)*x)*x))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg _)) hx.le)
  have hs := (hL _).trans ((chord hX m).trans hr)
  rw [map_sub,map_add,map_smul,map_sub,smul_eq_mul] at hs
  by_cases h₁ : L X ≤ L 1+2*α*x
  · exact Or.inl h₁
  refine Or.inr ⟨m,?_⟩
  have h₂ := mul_le_mul_of_nonneg_left (not_le.mp h₁).le (Nat.cast_nonneg (α:=ℝ) n)
  have h₃ := mul_le_mul_of_nonneg_left hhi hα.le
  rw [show (n:ℝ)=(m:ℝ)-1 by simp [m]] at h₂
  linarith only [hs,h₂,h₃]

#print axioms choose_power

end
end GaloisForLFunctions.HTGeometry.ProductFrames
