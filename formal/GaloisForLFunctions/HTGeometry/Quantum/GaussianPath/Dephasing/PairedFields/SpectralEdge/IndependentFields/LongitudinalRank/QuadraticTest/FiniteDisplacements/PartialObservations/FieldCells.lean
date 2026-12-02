import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # A polynomial number of field cells at inverse-polynomial resolution -/

open Set Finset Filter
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
noncomputable section

abbrev Cell (K : ℕ) := Fin (8*K^17+1)

def cellCenter (K : ℕ) (i : Cell K) : ℝ := i.val/(4*(K:ℝ)^16)-(K:ℝ)

/-- Every field in [-K,K] lies strictly within half a cell radius
of a grid center. The larger open cell has diameter K⁻¹⁶. -/
theorem field_cell {K : ℕ} (hK : 0<K) {x : ℝ} (hx : |x|≤K) :
    ∃ i : Cell K, |x-cellCenter K i|<1/(2*(K:ℝ)^16) := by
  let q := 4*(K:ℝ)^16
  have hq : 0<q := by dsimp only [q]; positivity
  have hK' : 0<(K:ℝ)^16 := by positivity
  have h := abs_le.mp hx
  have h₀ : 0≤(x+K)*q := mul_nonneg (by linarith only [h.1]) hq.le
  let j := ⌊(x+K)*q⌋₊
  have hj : (j:ℝ)≤(x+K)*q := Nat.floor_le h₀
  have hju : (x+K)*q<(j:ℝ)+1 := Nat.lt_floor_add_one _
  have htop : j≤8*K^17 := by
    have hh := hj.trans (mul_le_mul_of_nonneg_right (show x+(K:ℝ)≤K+K by linarith only [h.2]) hq.le)
    have he : ((K:ℝ)+K)*q=8*(K:ℝ)^17 := by dsimp only [q]; ring
    exact_mod_cast hh.trans_eq he
  refine ⟨⟨j,Nat.lt_succ_of_le htop⟩,?_⟩
  change |x-((j:ℝ)/q-K)|<1/(2*(K:ℝ)^16)
  have hlo := (div_le_iff₀ hq).mpr hj
  rw [abs_of_nonneg (by linarith only [hlo] : 0≤x-((j:ℝ)/q-K))]
  have hl := (lt_div_iff₀ hq).mpr hju
  have hdiff : (j+1:ℝ)/q-(j:ℝ)/q=1/q := by ring
  have hcomp : 1/q≤1/(2*(K:ℝ)^16) := one_div_le_one_div_of_le (by positivity)
    (by dsimp only [q]; linarith only [hK'])
  linarith only [hl,hdiff,hcomp]

/-- The number of cells and the diameter loss are polynomial. Every
strict exponential gap absorbs both, including a union over sites. -/
theorem eventually_cell_price {a b τ B : ℝ} (ha : 1<a) (hab : a<b) (hbτ : b<τ) (hB : 0≤B) :
    ∀ᶠ K : ℕ in atTop, (K:ℝ)*a^K*(8*K^17+1)*(2*(B*K^17/τ^K))≤(b/τ)^K := by
  have ha₀ := zero_lt_one.trans ha
  have hb := ha₀.trans hab
  have hτ := hb.trans hbτ
  have hq := (one_lt_div ha₀).mpr hab
  have hl := (tendsto_pow_const_div_const_pow_of_one_lt 35 hq).const_mul (18*B)
  have he := hl.eventually_lt_const (by simp : 18*B*0<1)
  filter_upwards [he,eventually_ge_atTop 1] with K hk hK
  have hK' : (1:ℝ)≤K := by exact_mod_cast hK
  have hpoly : 18*B*(K:ℝ)^35<(b/a)^K := by
    change 18*B*((K:ℝ)^35/(b/a)^K)<1 at hk
    rwa [←mul_div_assoc,div_lt_one (pow_pos (div_pos hb ha₀) _)] at hk
  rw [div_pow] at hpoly ⊢
  have hpow : 1≤(K:ℝ)^17 := one_le_pow₀ hK'
  have hc : 8*(K:ℝ)^17+1≤9*(K:ℝ)^17 := by linarith only [hpow]
  calc
    _ ≤ (K:ℝ)*a^K*(9*K^17)*(2*(B*K^17/τ^K)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity)
    _ = (18*B*(K:ℝ)^35*a^K)/τ^K := by ring
    _ ≤ b^K/τ^K := div_le_div_of_nonneg_right ((lt_div_iff₀ (pow_pos ha₀ _)).mp hpoly).le (pow_nonneg hτ.le _)

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
