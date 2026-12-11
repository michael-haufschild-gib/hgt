import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.FixedError.CentralStrips.OneCoordinate

/-! # Growth of affordable-to-hard odds across successive gate strips -/

namespace GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError.CentralStrips
noncomputable section

/-- A lower boundary estimate at each endpoint compounds multiplicatively
in the odds until the occupation reaches one. -/
theorem odds_growth {F : ℕ→ℝ} {L : ℕ} {D : ℝ} (hD : 0<D)
    (hb : ∀ j, 0≤F j ∧ F j≤1)
    (hstrip : ∀ j, profile (F j)≤D*(F (j+L)-F j)) (s r : ℕ) (hr : F (s+r*L)<1) :
    (1+1/D)^r * (F s/(1-F s)) ≤ F (s+r*L)/(1-F (s+r*L)) := by
  have hm (j) : F j ≤ F (j+L) := by
    have hp := (profile_nonneg ⟨(hb j).1,(hb j).2⟩).trans (hstrip j)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hp hD)
  have hstep (j) (hj : F (j+L)<1) : (1+1/D)*(F j/(1-F j)) ≤ F (j+L)/(1-F (j+L)) := by
    have h0 := sub_pos.mpr ((hm j).trans_lt hj)
    have h1 := sub_pos.mpr hj
    have hlow : F j*(1-F (j+L)) ≤ D*(F (j+L)-F j) :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (hm j) _) (hb j).1).trans (hstrip j)
    rw [←mul_div_assoc,div_le_div_iff₀ h0 h1]
    field_simp [ne_of_gt hD]
    linarith only [hlow]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul,←Nat.add_assoc] at hr ⊢
    have hprev := (hm (s+r*L)).trans_lt hr
    calc
      _ = (1+1/D)*((1+1/D)^r*(F s/(1-F s))) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hprev) (by positivity : 0≤1+1/D)
      _ ≤ _ := hstep _ hr

#print axioms odds_growth
end
end GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError.CentralStrips
