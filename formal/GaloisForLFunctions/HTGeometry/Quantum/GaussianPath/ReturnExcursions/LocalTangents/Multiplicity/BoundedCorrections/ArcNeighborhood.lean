import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.LocalTangents.Multiplicity.BoundedCorrections.TenthArc

/-! # A fixed-error affordable neighborhood around a fitted phase pattern -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
noncomputable section
private abbrev Bits (N : ℕ) := Fin N → Bool
private abbrev Reg (N : ℕ) := Matrix (Bits N) (Bits N) ℂ

/-- The physical 1/10 ball gains an entire operator-norm neighborhood
around a phase pattern. Only levels within γ of either edge cost gates. -/
theorem tenth_edge_neighborhood {N : ℕ} (hN : 2≤N) (V : unitary (Reg N))
    (u : Bits N → ℂ) (hu : ∀ i, ‖u i‖=1) (hbase : ∀ i, 199/200≤(u i).re)
    (γ : ℝ) (hγ : 0≤γ) (hsmall : γ≤1/400) :
    let b := (16*(2:ℝ)^N)⁻¹
    let h := (γ*b/64)*b
    ∀ Y : Reg N, ‖Y-V.val*diagonal u*star V.val‖≤h →
      HasProjectiveCircuitApproximation N (1/10) (((edgeLevels u γ).card^2+1)*(2*N+1)) Y := by
  intro b h Y hY
  obtain ⟨z,hz,C,hC,hfit⟩ := tenth_arc_gain hN V u hu hbase γ hγ hsmall
  have hD : 1≤(2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hb : 0≤b := by dsimp only [b]; positivity
  have hb' : b≤1 := by
    change (16*(2:ℝ)^N)⁻¹≤1
    rw [inv_eq_one_div,div_le_iff₀ (by positivity : 0<16*(2:ℝ)^N)]
    linarith only [hD]
  have h0 : 0≤h := mul_nonneg (div_nonneg (mul_nonneg hγ hb) (by norm_num)) hb
  have hh : h≤1/400 := by
    calc h ≤ (γ*1/64)*1 := mul_le_mul (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hb' hγ) (by norm_num)) hb' hb (by positivity)
         _ ≤ 1/400 := by linarith only [hsmall]
  have hslack : Real.sqrt ((1/10:ℝ)^2-h)≤1/10-h := Real.sqrt_le_iff.mpr
    ⟨by linarith only [hh],by nlinarith only [h0,sq_nonneg h]⟩
  refine ⟨z,hz,C,hC,(norm_sub_le_norm_sub_add_norm_sub Y (V.val*diagonal u*star V.val) _).trans ?_⟩
  exact (add_le_add hY (hfit.trans hslack)).trans_eq (by ring)

#print axioms tenth_edge_neighborhood
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
