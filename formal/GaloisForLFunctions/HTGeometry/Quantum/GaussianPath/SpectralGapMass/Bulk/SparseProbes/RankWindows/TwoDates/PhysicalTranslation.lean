import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.TwoDates.Midpoints

/-! # A shared unitary and an update at two physical observation dates -/

open Matrix Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows.TwoDates
noncomputable section
private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
variable {N : ℕ}

private def fits (X M : unitary (Reg N)) (r : ℕ) (e : ℝ) :=
  ∃ R : Reg N, R.rank≤r ∧ ‖X.val-M.val-R‖≤e

/-- A common change of input and output basis preserves the error and rank. -/
private theorem fits_transport (L T : unitary (Reg N)) {X M : unitary (Reg N)} {r : ℕ} {e : ℝ}
    (h : fits X M r e) : fits (L*X*T) (L*M*T) r e := by
  obtain ⟨R,hR,he⟩ := h
  refine ⟨L.val*R*T.val,((rank_mul_le_left ..).trans (rank_mul_le_right ..)).trans hR,?_⟩
  change ‖L.val*X.val*T.val-L.val*M.val*T.val-L.val*R*T.val‖≤e
  rw [←sub_mul,←sub_mul,←mul_sub,←mul_sub,CStarRing.norm_mul_mem_unitary _ T.2,
    CStarRing.norm_mem_unitary_mul _ L.2]
  exact he

private def evolution (H : selfAdjoint (Reg N)) (v : ℝ) : unitary (Reg N) :=
  ⟨_,unitaryEvolution_mem_unitary H.2 v⟩

/-- At the two dates the targets are B and W B. Both may have arbitrary
complexity. Rank allowances apply separately to the two measurements. -/
def twoDateFit (H : selfAdjoint (Reg N)) (v t : ℝ) (W : unitary (Reg N)) (r s : ℕ) (e : ℝ) :=
  ∃ B : unitary (Reg N), fits (evolution H v) B r e ∧ fits (evolution H (v+t)) (W*B) s e

/-- Moving both dates along the physical orbit leaves the exact tradeoff
unchanged. It depends only on the spectrum of the lag after the update W. -/
theorem physical_pair_iff (H : selfAdjoint (Reg N)) (v t : ℝ) (W : unitary (Reg N)) (r s : ℕ)
    {a : ℝ} (ha : 0≤a) (hab : 2*a≤π/2) :
    twoDateFit H v t W r s (2*sin a) ↔ tailRank (W⁻¹*evolution H t) (2*sin (2*a))≤r+s := by
  let V := evolution H v
  let U := evolution H t
  have hUV : evolution H (v+t)=U*V := by
    apply Subtype.ext
    exact (show unitaryEvolution H.val t*unitaryEvolution H.val v=unitaryEvolution H.val (v+t) by
      simpa only [add_sub_cancel_left] using unitaryEvolution_sub_mul H (v+t) v).symm
  rw [←shared_rank_iff W (evolution H t) r s ha hab]
  constructor
  · rintro ⟨B,h₁,h₂⟩
    have hX : fits W (W*B*V⁻¹) r (2*sin a) := by
      simpa only [V,mul_assoc,mul_inv_cancel_right,mul_inv_cancel, mul_one] using
        fits_transport W V⁻¹ h₁
    have hY : fits U (W*B*V⁻¹) s (2*sin a) := by
      rw [hUV] at h₂
      simpa only [one_mul,mul_inv_cancel_right] using fits_transport 1 V⁻¹ h₂
    obtain ⟨R,hr,hR⟩ := hX
    obtain ⟨Q,hq,hQ⟩ := hY
    exact ⟨_,R,Q,hr,hq,hR,hQ⟩
  · rintro ⟨M,R,Q,hr,hq,hR,hQ⟩
    refine ⟨W⁻¹*M*V,?_,?_⟩
    · simpa only [inv_mul_cancel,one_mul] using fits_transport W⁻¹ V
        (show fits W M r (2*sin a) from ⟨R,hr,hR⟩)
    · rw [hUV]
      simpa only [←mul_assoc,mul_inv_cancel,one_mul] using
        fits_transport 1 V (show fits U M s (2*sin a) from ⟨Q,hq,hQ⟩)

#print axioms physical_pair_iff
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows.TwoDates
