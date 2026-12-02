import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Stability of a three-moment test after removing energy levels -/

open Finset
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest
noncomputable section

/-- Alternating volume of three real columns. -/
def minor (a b c : Fin 3→ℝ) : ℝ :=
  a 0*(b 1*c 2-b 2*c 1)+a 1*(b 2*c 0-b 0*c 2)+a 2*(b 0*c 1-b 1*c 0)

private theorem minor_bound {a b c : Fin 3→ℝ} {A B C : ℝ}
    (ha : ∀ i, |a i|≤A) (hb : ∀ i, |b i|≤B) (hc : ∀ i, |c i|≤C) :
    |minor a b c|≤6*A*B*C := by
  have hB : 0≤B := (abs_nonneg _).trans (hb 0)
  have hC : 0≤C := (abs_nonneg _).trans (hc 0)
  have pair (i j) : |b i*c j|≤B*C := by
    rw [abs_mul]
    exact mul_le_mul (hb _) (hc _) (abs_nonneg _) hB
  have term (i j k) : |a i*(b j*c k-b k*c j)|≤A*(2*(B*C)) := by
    rw [abs_mul]
    have hdiff := (abs_sub (b j*c k) (b k*c j)).trans (add_le_add (pair j k) (pair k j))
    rw [←two_mul] at hdiff
    exact mul_le_mul (ha _) hdiff (abs_nonneg _) ((abs_nonneg _).trans (ha 0))
  unfold minor
  exact (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans
    (add_le_add (term 0 1 2) (term 1 2 0))) (term 2 0 1)).trans_eq (by ring))

/-- A change of at most δ in each entry of three columns in the unit
cube changes their alternating volume by at most 18δ. -/
theorem minor_stability {a b c a' b' c' : Fin 3→ℝ} {δ : ℝ}
    (ha : ∀ i, |a' i|≤1) (hb : ∀ i, |b i|≤1) (hb' : ∀ i, |b' i|≤1) (hc : ∀ i, |c i|≤1)
    (h₁ : ∀ i, |a i-a' i|≤δ) (h₂ : ∀ i, |b i-b' i|≤δ) (h₃ : ∀ i, |c i-c' i|≤δ) :
    |minor a b c-minor a' b' c'|≤18*δ := by
  have he : minor a b c-minor a' b' c'=minor (a-a') b c+minor a' (b-b') c+minor a' b' (c-c') := by
    simp only [minor,Pi.sub_apply]
    ring
  rw [he]
  exact (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans
    (add_le_add (minor_bound (a:=a-a') h₁ hb hc) (minor_bound (b:=b-b') ha h₂ hc)))
    (minor_bound (c:=c-c') ha hb' h₃)).trans_eq (by ring))

/-- Removing a scalar and a multiple of the energy from the measured
column preserves the determinant, whatever the sizes of both coefficients. -/
theorem minor_residual {a b c : Fin 3→ℝ} {ρ : ℝ}
    (ha : ∀ i, |a i|≤1) (hb : ∀ i, |b i|≤1) (u v : ℝ)
    (h : ∀ i, |c i-u*a i-v*b i|≤ρ) : |minor a b c|≤6*ρ := by
  let e (i : Fin 3) := c i-u*a i-v*b i
  have he : minor a b c=minor a b e := by dsimp only [minor,e]; ring
  rw [he]
  simpa only [mul_one] using minor_bound (c:=e) ha hb h

#print axioms minor_stability
#print axioms minor_residual
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest
