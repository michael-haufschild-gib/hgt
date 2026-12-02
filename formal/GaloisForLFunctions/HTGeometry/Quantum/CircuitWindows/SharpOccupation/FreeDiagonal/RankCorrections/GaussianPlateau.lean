import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.RankCorrections.SpectralBound
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.RankCorrections.PhysicalClock
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EigenstatePreparation.BellBlocks.JointMarginals.SparseRays

/-! # The low-complexity tail of the plateau survives arbitrary rank corrections -/

open Matrix Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal.RankCorrections
open EigenstatePreparation.BellBlocks.JointMarginals
noncomputable section

theorem scalar_fraction_le {K : ℕ} (H : selfAdjoint (PrecisionReturns.Register K)) (r s l : ℕ)
    (ε u T : ℝ) (hT : 0≤T) : visitFraction H 0 ε u (u+T) ≤ fraction H r s l ε u T := by
  unfold visitFraction fraction
  rw [add_sub_cancel_left]
  apply div_le_div_of_nonneg_right _ hT
  apply measureReal_mono _ (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)
  apply inter_subset_inter_left
  rintro t ⟨z,hz,C,hC,hfit⟩
  exact ⟨z • C.eval.val,layer_contains_circuit
    (mem_phaseCircuitMatrixImageAtMost_iff.mpr ⟨z,hz,C,hC.trans (Nat.zero_le r),rfl⟩),
    0,by simp,by simpa only [sub_zero] using hfit⟩

/-- A strict enlargement of the arc base pays simultaneously for a linear
output gate budget, an input budget proportional to dimension divided by
qubit count, and an arbitrary perturbation of a fixed rank fraction. -/
theorem gaussian_rank_corrected_occupation {ε a b : ℝ} (hε : ε∈Ioo (0:ℝ) (Real.sqrt 2))
    (ha : 0<a) (hax : a<physicalArc ε) (hxb : physicalArc ε<b) :
    ∃ c > (0:ℝ), ∃ ρ > (0:ℝ), ∃ g > (0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (PrecisionReturns.Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      ∀ r s l : ℕ, (r:ℝ)≤c*K → ((K:ℝ)+1)*s ≤ g*(2:ℝ)^K → (l:ℝ)≤ρ*(2:ℝ)^K →
        ∀ o : ℝ→ℝ, ∀ᶠ T : ℝ in atTop,
        a^(2^K:ℕ) < fraction H r s l ε (o T) T ∧ fraction H r s l ε (o T) T<b^(2^K:ℕ) := by
  obtain ⟨h,hh,ρ,hρ,g,hg,hspec⟩ := spectral_rank_bound hε hxb
  obtain ⟨c,hc,hline⟩ := gaussian_sparse_eigenstate_overlap (h^2) (sq_pos_of_pos hh)
  obtain ⟨m,hm⟩ := FiniteRecords.gaussian_finite_physical_rates_full
  have he : ε∈Ioo (0:ℝ) 2 := ⟨hε.1,hε.2.trans (by norm_num)⟩
  refine ⟨min c 1,lt_min hc zero_lt_one,ρ,hρ,g,hg,?_⟩
  filter_upwards [hline,hm,gaussian_path_all_prefixes_maximally_projective] with ω hw hfinite hmax
  filter_upwards [(tendsto_add_atTop_nat 3).eventually hspec,(tendsto_add_atTop_nat 1).eventually hw,
    hfinite _ (polynomial_subcritical 0) ε he a b ha hax hxb] with k hvol hover hlower
  intro K H r s l hr hs hl o
  let e := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
  let V := hermitianEigenbasisUnitary H.2.isHermitian
  have hK : 0≤(K:ℝ) := Nat.cast_nonneg _
  have hrK : r≤K := by
    have h := hr.trans (mul_le_mul_of_nonneg_right (min_le_right c 1) hK)
    simpa only [one_mul,Nat.cast_le] using h
  have hbound := hvol _ e V r s l hrK hs hl (by
    intro C hC B i j
    apply (sq_le_sq₀ (norm_nonneg _) hh.le).mp
    apply hover C _ B i j
    have h' := ((Nat.cast_le (α:=ℝ)).mpr hC).trans (hr.trans (mul_le_mul_of_nonneg_right (min_le_left c 1) hK))
    change (C.gateCount:ℝ)≤c*(((k+1:ℕ):ℝ)+2)
    rwa [show (((k+1:ℕ):ℝ)+2)=(K:ℝ) by dsimp only [K]; push_cast; ring])
  have hup := corrected_clock_upper e H (maximallyProjectiveEnergy_equiv e.symm (hmax k)) r s l he.2.le o hbound
  filter_upwards [hup,eventually_ge_atTop (2*(2:ℝ)^(((2:ℕ)^K)^m)),eventually_gt_atTop (0:ℝ)] with T hu ht ht'
  exact ⟨((hlower 0 (Nat.zero_le _) (o T)).1 T ht).1.trans_le
    (scalar_fraction_le H r s l ε (o T) T ht'.le),hu⟩

#print axioms gaussian_rank_corrected_occupation
end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal.RankCorrections
