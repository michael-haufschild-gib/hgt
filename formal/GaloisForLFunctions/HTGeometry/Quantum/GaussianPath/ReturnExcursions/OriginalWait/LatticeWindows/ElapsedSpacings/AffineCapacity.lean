import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.ElapsedSpacings.AffineLattice
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.CollisionSpacings.Capacity

/-! # Determinant and short-vector bounds at double-exponential winding scale -/

open Finset Real Matrix
open GaloisForLFunctions.HTGeometry.KleinbockMargulis
namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.ElapsedSpacings
noncomputable section

private theorem exponential_room {m : ℕ} (hm : 5 ≤ m) : 4*((m:ℝ)+2) ≤ 2^m := by
  induction m,hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ,Nat.cast_succ]
    have hw : 5 ≤ (m:ℝ) := by exact_mod_cast hm
    linarith only [ih,hw]

private theorem product_widths {m : ℕ} (hm : 2 ≤ m) (h : Fin m→ℝ) (hp : ∀ i, 0<h i)
    (hs : ∑ i,h i ≤ 1/8) : (4*((m:ℝ)+2))^m*(∏ i,h i) ≤ 1 := by
  let c := 4*((m:ℝ)+2)
  have hc : 0<c := by dsimp only [c]; positivity
  have hsum : ∑ i,c*h i ≤ m := by
    rw [←mul_sum]
    have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
    have hh := mul_le_mul_of_nonneg_left hs hc.le
    dsimp only [c] at hh ⊢
    linarith only [hh,hm']
  have hlog : log (∏ i,c*h i) ≤ 0 := by
    rw [Real.log_prod fun i _ => (mul_pos hc (hp i)).ne']
    refine (sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (mul_pos hc (hp i))).trans ?_
    simpa only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sub_nonpos] using hsum
  have hprod := Real.exp_le_exp.mpr hlog
  simpa only [Real.exp_log (prod_pos (fun i _ => mul_pos hc (hp i))),Real.exp_zero,prod_mul_distrib,
    prod_const,card_univ,Fintype.card_fin,c] using hprod

/-- A translated error box with total half-width at most one eighth has
enough determinant after adding a homogeneous slice and the winding axis. -/
theorem affine_capacity {m : ℕ} (hm : 5 ≤ m) (h : Fin m→ℝ) (hp : ∀ i, 0<h i) (hs : ∑ i,h i ≤ 1/8) :
    let R := 1/((m:ℝ)+2)
    let Q := (2:ℝ)^m
    let b := R/2
    let a := R/(2*Q)
    let w (i) := R/h i
    ∀ γ y : Fin m→ℝ, let A := affineLattice b a w γ y
      R ≤ latticeWedgeNorm A ⊤ ∧ ∀ n : ℤ, |(n:ℝ)| ≤ Q → ∀ q : Fin m→ℤ,
        (∀ i, |(n:ℝ)*y i+γ i-q i|<h i) →
        ∃ z : Fin (m+2)→ℤ, z 0=1 ∧ z (Fin.succ 0)=n ∧ ‖A.mulVec (intToReal z)‖<R ∧ latticeDelta A<R := by
  intro R Q b a w γ y A
  have hm' : 0<(m:ℝ)+2 := by positivity
  have hR : 0<R := one_div_pos.mpr hm'
  have hQ : 0<Q := by dsimp only [Q]; positivity
  have hP : 0<∏ i,h i := prod_pos (fun i _ => hp i)
  have h₁ := exponential_room hm
  have h₂ := product_widths (by omega : 2 ≤ m) h hp hs
  have hvol : 4*((m:ℝ)+2)*Q*(∏ i,h i) ≤ R^m := by
    rw [show R^m=1/((m:ℝ)+2)^m by rw [one_div_pow]]
    apply (le_div_iff₀ (pow_pos hm' m)).mpr
    calc _ ≤ Q*Q*(∏ i,h i)*((m:ℝ)+2)^m := by
               gcongr
         _ = (4*((m:ℝ)+2))^m*(∏ i,h i) := by
               rw [mul_pow,show (4:ℝ)^m=Q*Q by dsimp only [Q]; rw [←mul_pow]; norm_num]; ring
         _ ≤ 1 := h₂
  constructor
  · rw [latticeWedgeNorm_top,det_affineLattice]
    have hb : 0<b := half_pos hR
    have ha : 0<a := div_pos hR (mul_pos (by norm_num) hQ)
    have hw (i) : 0<w i := div_pos hR (hp i)
    rw [abs_of_pos (mul_pos hb (mul_pos ha (prod_pos (fun i _ => hw i))))]
    change R ≤ R/2*(R/(2*Q)*∏ i,R/h i)
    rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
    have hh := mul_le_mul_of_nonneg_left hvol hR.le
    have hscale : R*((m:ℝ)+2)=1 := one_div_mul_cancel hm'.ne'
    have hc : 4*Q*(∏ i,h i) ≤ R*R^m := calc
      _ = (R*((m:ℝ)+2))*(4*Q*(∏ i,h i)) := by rw [hscale,one_mul]
      _ = R*(4*((m:ℝ)+2)*Q*(∏ i,h i)) := by ring
      _ ≤ R*R^m := hh
    have he : R/2*(R/(2*Q)*(R^m/(∏ i,h i))) = R*(R*R^m/(4*Q*(∏ i,h i))) := by ring
    rw [he]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ((one_le_div (by positivity)).mpr hc) hR.le
  · intro n hn q hq
    apply short_affine_vector b a w γ y n q hR
    · rw [abs_of_pos (half_pos hR)]; exact half_lt_self hR
    · rw [abs_mul,abs_of_pos (div_pos hR (mul_pos (by norm_num) hQ))]
      calc _ ≤ a*Q := mul_le_mul_of_nonneg_left hn (div_pos hR (mul_pos (by norm_num) hQ)).le
           _ = R/2 := by dsimp only [a]; field_simp
           _ < _ := half_lt_self hR
    · intro i
      rw [abs_mul,abs_of_pos (div_pos hR (hp i))]
      exact (mul_lt_mul_of_pos_left (hq i) (div_pos hR (hp i))).trans_eq (div_mul_cancel₀ _ (hp i).ne')

#print axioms affine_capacity
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.ElapsedSpacings
