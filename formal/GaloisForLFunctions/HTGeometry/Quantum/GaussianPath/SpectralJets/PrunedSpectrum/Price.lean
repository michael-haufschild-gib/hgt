import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.BigOperators

/-! # The exponent cost of deleting a fraction of order 1/K -/

namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
noncomputable section
variable {K D L n m : ℕ} {x y : ℝ}

/-- Size in powers of the Hilbert dimension. -/
def Cap (D : ℕ) (x : ℝ) (n : ℕ) : Prop := 0 ≤ x ∧ x ≤ (D:ℝ)^n

namespace Cap

theorem mono (h : Cap D x n) (hD : 1 ≤ D) (hle : n ≤ m) : Cap D x m :=
  ⟨h.1,h.2.trans (pow_le_pow_right₀ (by exact_mod_cast hD) hle)⟩

theorem single (h : 0 ≤ x) (hx : x ≤ D) : Cap D x 1 := ⟨h,by rwa [pow_one]⟩

theorem one (D : ℕ) : Cap D 1 0 := ⟨zero_le_one,by simp⟩

theorem mul (hx : Cap D x n) (hy : Cap D y m) : Cap D (x*y) (n+m) := by
  refine ⟨mul_nonneg hx.1 hy.1,?_⟩
  rw [pow_add]
  exact mul_le_mul hx.2 hy.2 hy.1 (pow_nonneg (Nat.cast_nonneg _) _)

theorem pow (hx : Cap D x n) (m : ℕ) : Cap D (x^m) (n*m) :=
  ⟨pow_nonneg hx.1 _,(pow_le_pow_left₀ hx.1 hx.2 m).trans_eq (pow_mul _ _ _).symm⟩

theorem add (hx : Cap D x n) (hy : Cap D y m) (hD : 2 ≤ D) : Cap D (x+y) (n+m+1) := by
  have h1 : 1 ≤ D := by omega
  have hx' := (hx.mono h1 (Nat.le_add_right n m)).2
  have hy' := (hy.mono h1 (Nat.le_add_left m n)).2
  refine ⟨add_nonneg hx.1 hy.1,(add_le_add hx' hy').trans ?_⟩
  rw [pow_succ,←mul_two]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hD) (by positivity)

theorem factorial (D : ℕ) : Cap D D.factorial D :=
  ⟨Nat.cast_nonneg _,by exact_mod_cast Nat.factorial_le_pow D⟩

end Cap

/-- The full determinant may lose order K D² powers of D. Paying for
D/(4K) integer pivots brings this down to order K² D per pivot. -/
theorem determinant_price (hK : 1 ≤ K) (hD : 4 ≤ D) (hL : L ≤ K)
    (hM : Cap D x (64*K*D)) :
    let r := D/(4*K)+1
    let B := D*(2*(1+2*L*D))
    let a := ((D:ℝ)^(1024*K^2*D))⁻¹
    ((D.factorial:ℝ)*x^D*a^r)^2 < ((D:ℝ)^8)⁻¹^B := by
  intro r B a
  have hD1 : 1 < (D:ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hDr : D < 4*K*r := Nat.lt_mul_div_succ D (by omega)
  have hkd : D ≤ K*D*D := (Nat.le_mul_of_pos_left D hK).trans
    (Nat.le_mul_of_pos_right _ (show 0 < D by omega))
  have hB : B ≤ 6*K*D*D := by
    have h : L*D ≤ K*D := Nat.mul_le_mul_right D hL
    dsimp only [B]
    linarith only [Nat.mul_le_mul_right D h,hkd]
  have hexp : (D+64*K*D*D)*2 + 8*B < 1024*K^2*D*r*2 := by
    have hh : K*D*D ≤ K*D*(4*K*r) := Nat.mul_le_mul_left _ hDr.le
    have hd : 0 < D := by omega
    linarith only [hh,hkd,hB,hd]
  have hb := ((Cap.factorial D).mul (hM.pow D)).pow 2
  rw [mul_pow]
  simp only [a,inv_pow,←pow_mul]
  rw [←div_eq_mul_inv,div_lt_iff₀ (by positivity),inv_mul_eq_div,lt_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right hb.2 (by positivity)).trans_lt
  rw [←pow_add]
  exact pow_lt_pow_right₀ hD1 hexp

#print axioms determinant_price
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
