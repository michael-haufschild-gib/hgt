import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.DoublyExponentialScale

/-! # Exponential lower threshold after paying for the crossing witness -/

open Filter Topology
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast
noncomputable section

/-- The extra reading costs a fixed square factor and a shorter
interval of fits. Both fit inside the original exponential estimate. -/
theorem contrast_price (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0<n → ∀ h : ℝ, 0≤h → h≤C*(4*n) →
      let D := 4*n
      let B : ℝ := D.choose (2*n)
      let δ := (1/200)/(1+h)
      let L := (11/10:ℝ)^D
      2*(B^2*(9/10)^D)+2*B*(2^n*(3/2)^D) ≤
        δ/(L+δ)*((B*(1-(9/80:ℝ)^2/2)^(2*n))*(1/200))^2 := by
  filter_upwards [positive_window_price (1000000*(1+C))] with n hp hn h hh hh'
  intro D B δ L
  let H := 1000000*(1+h)
  have hN : (1:ℝ)≤4*n := by exact_mod_cast (show 1≤4*n by omega)
  have hH : H≤1000000*(1+C)*(4*n) := by
    dsimp only [H]
    linarith only [hN,hh']
  have hHp : 0≤H := by dsimp only [H]; positivity
  let a : ℝ := (1/80)/(1+H)
  let X : ℝ := B*(1-(9/80:ℝ)^2/2)^(2*n)
  have hprice := hp H hHp hH
  change B^2*(9/10)^D≤a/(L+a)*X^2-B*(2^n*(3/2)^D) at hprice
  have hL : 1≤L := one_le_pow₀ (by norm_num)
  have hLp : 0<L := zero_lt_one.trans_le hL
  have ha : 0<a := by dsimp only [a]; positivity
  have hδ : 0<δ := by dsimp only [δ]; positivity
  have hδ₁ : δ≤1 := (div_le_one (by positivity : 0<1+h)).mpr (by linarith only [hh])
  have hsmall : 320000*a≤δ := by
    dsimp only [a,δ,H]
    field_simp [show 1+h≠0 by positivity,show 1+(1000000:ℝ)*(1+h)≠0 by positivity]
    linarith only [hh]
  have hrat : 2*(a/(L+a))≤δ/(L+δ)*(1/200:ℝ)^2 := calc
    _ ≤ 2*(a/L) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left ha.le hLp (le_add_of_nonneg_right ha.le)) (by norm_num)
    _ ≤ δ/(4*L)*(1/200:ℝ)^2 := by
      field_simp [hLp.ne']
      linarith only [hsmall]
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hδ.le (by positivity)
      (by linarith only [hL,hδ₁])) (sq_nonneg _)
  have hmain := mul_le_mul_of_nonneg_right hrat (sq_nonneg X)
  change 2*(B^2*(9/10)^D)+2*B*(2^n*(3/2)^D)≤δ/(L+δ)*(X*(1/200))^2
  nlinarith only [hprice,hmain]

#print axioms contrast_price
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast
