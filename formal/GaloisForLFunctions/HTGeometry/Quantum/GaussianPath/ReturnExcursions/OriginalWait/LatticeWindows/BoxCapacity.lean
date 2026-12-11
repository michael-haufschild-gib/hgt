import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.FullRank
import GaloisForLFunctions.HTGeometry.KleinbockMargulis.LinearForms
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Winding horizons attainable by the scale restrictions of quantitative nondivergence -/

open Set Real Finset
open scoped BigOperators
namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows
noncomputable section
open KleinbockMargulis

/-- The first coordinate is the common winding. Transposition places
the frequency vector in the first column of the shear. -/
def windingLattice {m : ℕ} (a : ℝ) (w y : Fin m → ℝ) :=
  Matrix.diagonal (Fin.cons a w) * (unipotentMat y).transpose

private theorem full_winding_wedge {m : ℕ} {a : ℝ} {w : Fin m → ℝ}
    (ha : 0 < a) (hw : ∀ i, 0 < w i) (y : Fin m → ℝ) :
    latticeWedgeNorm (windingLattice a w y) ⊤ = a*∏ i,w i := by
  rw [latticeWedgeNorm_top,windingLattice,Matrix.det_mul,Matrix.det_transpose,
    det_unipotentMat,mul_one,Matrix.det_diagonal,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  exact abs_of_pos (mul_pos ha (Finset.prod_pos (fun i _ => hw i)))


/-- Axis weights enclose the winding-residual box in the marking cube of
radius ρ. The marking threshold is bounded by the reciprocal lattice rank
and by the full-rank covolume. The determinant may be chosen freely. -/
def AdmissibleBoxScales (m : ℕ) (Q : ℝ) (r : Fin m → ℝ) : Prop :=
  ∃ ρ > (0:ℝ), ∃ a > (0:ℝ), ∃ w : Fin m → ℝ, (∀ i, 0 < w i) ∧
    ((m:ℝ)+1)*ρ ≤ 1 ∧ (∀ y, ρ ≤ latticeWedgeNorm (windingLattice a w y) ⊤) ∧ a*Q ≤ ρ ∧ ∀ i, w i*r i ≤ ρ

/-- Exact box capacity after optimizing every axis weight and the total
covolume. At equality all scaled half-widths equal the reciprocal rank. -/
theorem admissibleBoxScales_iff {m : ℕ} {Q : ℝ} {r : Fin m → ℝ}
    (hQ : 0 < Q) (hr : ∀ i, 0 < r i) :
    AdmissibleBoxScales m Q r ↔ Q*(∏ i,r i) ≤ (1/((m:ℝ)+1))^m := by
  let R := 1/((m:ℝ)+1)
  have hk : 0 < (m:ℝ)+1 := by positivity
  have hR : 0 < R := one_div_pos.mpr hk
  have hprod : 0 < ∏ i,r i := Finset.prod_pos (fun i _ => hr i)
  constructor
  · rintro ⟨ρ,hρ,a,ha,w,hw,hcap,hdet,hq,hn⟩
    have hdet' := hdet 0
    rw [full_winding_wedge ha hw] at hdet'
    have hR' : ρ ≤ R := (le_div_iff₀ hk).mpr (by simpa only [mul_comm ρ] using hcap)
    have hz : ∏ i, (w i*r i) ≤ ρ^m := by
      calc ∏ i, (w i*r i) ≤ ∏ _i : Fin m, ρ :=
             Finset.prod_le_prod (fun i _ => (mul_pos (hw i) (hr i)).le) (fun i _ => hn i)
           _ = _ := by simp
    have hbound : (a*∏ i,w i)*(Q*∏ i,r i) ≤ ρ*ρ^m := calc
      _ = (a*Q)*∏ i,(w i*r i) := by rw [Finset.prod_mul_distrib]; ring
      _ ≤ _ := mul_le_mul hq hz (Finset.prod_nonneg (fun i _ => (mul_pos (hw i) (hr i)).le)) hρ.le
    have hcancel := (mul_le_mul_of_nonneg_right hdet' (mul_pos hQ hprod).le).trans hbound
    exact ((mul_le_mul_iff_right₀ hρ).mp hcancel).trans (pow_le_pow_left₀ hρ.le hR' m)
  · intro hvol
    refine ⟨R,hR,R/Q,div_pos hR hQ,fun i => R/r i,fun i => div_pos hR (hr i),?_,?_,?_,?_⟩
    · dsimp only [R]
      rw [mul_one_div_cancel hk.ne']
    · intro y
      rw [full_winding_wedge (div_pos hR hQ) (fun i => div_pos hR (hr i)),Finset.prod_div_distrib]
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      rw [div_mul_div_comm,le_div_iff₀ (mul_pos hQ hprod)]
      exact mul_le_mul_of_nonneg_left hvol hR.le
    · rw [div_mul_cancel₀ _ hQ.ne']
    · intro i
      rw [div_mul_cancel₀ _ (hr i).ne']

/-- At any fixed positive residual radius, no choice of the number of
coordinates permits this box test to reach arbitrarily large windings. -/
theorem fixed_radius_horizon {r Q : ℝ} (hr : 0 < r) (hQ : 0 < Q) (m : ℕ)
    (h : AdmissibleBoxScales m Q (fun _ => r)) : Q ≤ exp (1/r) := by
  have hcap := (admissibleBoxScales_iff hQ (fun _ => hr)).mp h
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hcap
  let x := (1/((m:ℝ)+1))/r
  have hx : 0 < x := div_pos (one_div_pos.mpr (by positivity)) hr
  have hpow : Q ≤ x^m := by
    rw [show x^m=(1/((m:ℝ)+1))^m/r^m by rw [←div_pow]]
    exact (le_div_iff₀ (pow_pos hr m)).mpr hcap
  have hm : (m:ℝ)*x ≤ 1/r := by
    dsimp only [x]
    rw [←mul_div_assoc, mul_one_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith)) hr.le
  calc Q ≤ x^m := hpow
       _ ≤ (exp x)^m := pow_le_pow_left₀ hx.le ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp x)) m
       _ = exp ((m:ℝ)*x) := (exp_nat_mul x m).symm
       _ ≤ exp (1/r) := exp_le_exp.mpr hm

/-- Residuals shrinking inversely with the number of coordinates admit an
exponential winding horizon, and the optimal base is exact. -/
theorem inverse_rank_radius {a Q : ℝ} (ha : 0 < a) (hQ : 0 < Q) (m : ℕ) :
    AdmissibleBoxScales m Q (fun _ => (1/((m:ℝ)+1))/a) ↔ Q ≤ a^m := by
  have hR : 0 < 1/((m:ℝ)+1) := by positivity
  rw [admissibleBoxScales_iff hQ (fun _ => div_pos hR ha)]
  let R := 1/((m:ℝ)+1)
  change Q*(∏ _ : Fin m,R/a) ≤ R^m ↔ _
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [div_pow,←mul_div_assoc,div_le_iff₀ (pow_pos ha m)]
  rw [mul_comm Q]
  exact mul_le_mul_iff_right₀ (pow_pos (show 0 < R from hR) m)

#print axioms admissibleBoxScales_iff
#print axioms fixed_radius_horizon
#print axioms inverse_rank_radius
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows
