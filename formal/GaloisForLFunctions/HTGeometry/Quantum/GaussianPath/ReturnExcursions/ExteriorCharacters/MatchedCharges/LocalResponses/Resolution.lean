import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.MatchedCharges.LocalResponses.Resolution.GridPrice

/-! # Joint resolution for all onsite and bond responses -/

open Filter
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.MatchedCharges.LocalResponses
noncomputable section

/-- Bits per charge when all twelve local directions per qubit are charged. -/
def bits (K : ℕ) := 2^K/(4096*K)

/-- The grid still fits inside the allowable label count at resolution
two to the negative Hilbert dimension divided by 4096 times the qubit count. -/
theorem response_price : ∀ᶠ K : ℕ in atTop, ∀ r≤12*K, ∀ q≤2^K,
    (((2*2^(bits K)*q+1)^r:ℕ):ℝ)≤(101/100:ℝ)^(2^K) := by
  filter_upwards [fine_grid_price] with K hK
  intro r hr q hq
  exact (hK r hr q hq).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

#print axioms response_price
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.MatchedCharges.LocalResponses
