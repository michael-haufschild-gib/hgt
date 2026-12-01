import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.DenseResonances.PositiveMass.Scale.Weight

/-! # Compulsory positive mass at the signed first-wait threshold -/

open Filter
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.DenseResonances.PositiveMass
noncomputable section

/-- The half-degree character at a tenth-error fit supplies squared
weight at base $199/200$. The bin count and specified signed target
consume only base $(11/10)(9/10)$. -/
theorem positive_mass_price (C M : ℝ) (hM : 0≤M) :
    ∀ᶠ n : ℕ in atTop, ∀ (b Z : ℝ), 0≤b →
      b≤1+2*C*(4*n)^2*(11/10:ℝ)^(4*n) →
      let B : ℝ := (4*n).choose (2*n)
      B^2*(199/200:ℝ)^(4*n)≤b*4*(B*(2^n*(3/2)^(4*n))+2*Z) →
      M*B^2*(9/10)^(4*n)<Z := by
  exact weighted_mass_price C M hM (by norm_num)

#print axioms positive_mass_price
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.DenseResonances.PositiveMass
