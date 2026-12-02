import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.RankCorrections.PhysicalClock

/-! # Finite observation of rank-corrected visits by scalar time translation -/

open Matrix Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal.RankCorrections
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K→Bool) (Fin K→Bool) ℂ

/-- Strict fits form an open time set even with an unrestricted correction space. -/
private def strictDates {K : ℕ} (H : selfAdjoint (Reg K)) (r s l : ℕ) (e : ℝ) : Set ℝ :=
  {t | ∃ M∈layerTargets K r s, ∃ R : Reg K, R.rank≤l ∧ ‖unitaryEvolution H.val t-M-R‖ < e}

private theorem strict_open {K : ℕ} (H : selfAdjoint (Reg K)) (r s l : ℕ) (e : ℝ) :
    IsOpen (strictDates H r s l e) := by
  have hu : Continuous (unitaryEvolution H.val) :=
    continuous_unitaryEvolution.comp (continuous_const.prodMk continuous_id)
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨M,hM,R,hr,ht⟩
  have ho : IsOpen {u : ℝ | ‖unitaryEvolution H.val u-M-R‖ < e} :=
    isOpen_lt ((hu.sub continuous_const).sub continuous_const).norm continuous_const
  exact Filter.mem_of_superset (ho.mem_nhds ht) fun u h => ⟨M,hM,R,hr,h⟩

private theorem shift_fit {K r s l : ℕ} (H : selfAdjoint (Reg K)) {τ t δ u f : ℝ}
    (hτ : τ∈visitSet H 0 δ) (ht : t∈strictDates H r s l u) (hf : δ+u≤f) :
    t+τ∈dates H r s l f := by
  obtain ⟨z,hz,C,hC,hper⟩ := hτ
  rw [zeroGateCircuit_eval C hC] at hper
  obtain ⟨M,hM,R,hr,hfit⟩ := ht
  let U := unitaryEvolution H.val t
  have hm := unitaryEvolution_sub_mul H (t+τ) τ
  rw [add_sub_cancel_right] at hm
  have hd : ‖unitaryEvolution H.val (t+τ)-z • U‖≤δ := by
    rw [←hm,show z • U=U*(z • 1) by rw [Matrix.mul_smul,mul_one],←mul_sub,
      CStarRing.norm_mem_unitary_mul _ (unitaryEvolution_mem_unitary H.2 t)]
    exact hper
  refine ⟨z • M,phase_closed_target hM z hz,z • R,(rank_smul_le z R).trans hr,?_⟩
  have he : unitaryEvolution H.val (t+τ)-z • M-z • R =
      (unitaryEvolution H.val (t+τ)-z • U)+z • (U-M-R) := by simp only [smul_sub]; abel
  rw [he]
  apply (norm_add_le ..).trans
  rw [norm_smul,hz,one_mul]
  exact (add_le_add hd hfit.le).trans hf

/-- A scalar almost-period replicates every corrected visit with only the
stated loss of precision. The resulting bound holds on every finite window. -/
theorem finite_corrected_duration {K r s l : ℕ} (H : selfAdjoint (Reg K)) {ε u δ f G p : ℝ}
    (he : ε<u) (hf : δ+u≤f) (hG : 0<G)
    (hclock : ∀ a : ℝ, ∃ τ∈Icc a (a+G), τ∈visitSet H 0 δ)
    (hh : ∀ᶠ T : ℝ in atTop, fraction H r s l f 0 T≤p)
    (a T : ℝ) (hT : 0≤T) :
    volume.real (dates H r s l ε ∩ Icc a (a+T)) ≤ p*(T+G) := by
  have hu : ∀ᶠ R : ℝ in atTop, volume.real (dates H r s l f ∩ Icc 0 R) ≤ p*R := by
    filter_upwards [hh,eventually_gt_atTop (0:ℝ)] with R hR hpos
    rw [fraction,zero_add] at hR
    exact (div_le_iff₀ hpos).mp hR
  apply le_trans _ (occupation_from_periods (strictDates H r s l u) _ (strict_open H r s l u).measurableSet hG
    (fun b => by
      obtain ⟨τ,hτ,hw⟩ := hclock b
      exact ⟨τ,hτ,fun t ht => shift_fit H hw ht hf⟩) hu a T hT)
  apply measureReal_mono _ (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)
  apply inter_subset_inter_left
  rintro t ⟨M,hM,R,hr,hfit⟩
  exact ⟨M,hM,R,hr,hfit.trans_lt he⟩

end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal.RankCorrections
