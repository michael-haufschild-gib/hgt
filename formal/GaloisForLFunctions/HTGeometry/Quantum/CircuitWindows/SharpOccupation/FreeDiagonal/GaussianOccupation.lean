import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.ExponentialBound
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EigenstatePreparation.BellBlocks.JointMarginals.SparseRays
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.FullRange.PhysicalRates

/-! # Sharp occupation exponent with one arbitrary diagonal circuit layer -/

open Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
open EigenstatePreparation.BellBlocks.JointMarginals
noncomputable section

private theorem empty_fraction {K : ℕ} (H : selfAdjoint (Register K)) (r s : ℕ)
    (ε a T : ℝ) (hT : 0≤T) :
    visitFraction H 0 ε a (a+T)≤layerFraction H r s ε a T := by
  unfold visitFraction layerFraction
  rw [add_sub_cancel_left]
  apply div_le_div_of_nonneg_right _ hT
  apply measureReal_mono _ (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)
  apply inter_subset_inter_left
  rintro t ⟨z,hz,C,hC,hfit⟩
  exact ⟨z • C.eval.val,layer_contains_circuit
    (mem_phaseCircuitMatrixImageAtMost_iff.mpr ⟨z,hz,C,hC.trans (Nat.zero_le r),rfl⟩),hfit⟩

/-- Even one free diagonal layer with independently prepared frames has
the empty-circuit occupation exponent. The output frame may spend a
small linear gate budget and the input frame any subcritical budget.
The observation origin may depend on its duration. -/
theorem gaussian_layer_occupation {ε l b : ℝ} (hε : ε∈Ioo (0:ℝ) (Real.sqrt 2))
    (hl : 0<l) (hlx : l<physicalArc ε) (hxb : physicalArc ε<b)
    (s : ℕ → ℕ) (hs : subcriticalBudget s) :
    ∃ c > (0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      ∀ (r : ℕ), (r:ℝ)≤c*K → ∀ a : ℝ → ℝ, ∀ᶠ T : ℝ in atTop,
        l^(2^K:ℕ)<layerFraction H r (s K) ε (a T) T ∧ layerFraction H r (s K) ε (a T) T<b^(2^K:ℕ) := by
  obtain ⟨a,ha,hspec⟩ := spectral_exponential hε hxb s hs
  obtain ⟨c,hc,hline⟩ := gaussian_sparse_eigenstate_overlap (a^2) (sq_pos_of_pos ha)
  obtain ⟨m,hm⟩ := FiniteRecords.gaussian_finite_physical_rates_full
  have hε' : ε∈Ioo (0:ℝ) 2 := ⟨hε.1,hε.2.trans (by norm_num)⟩
  refine ⟨min c 1,lt_min hc zero_lt_one,?_⟩
  filter_upwards [hline,hm,gaussian_path_all_prefixes_maximally_projective] with ω hw hfinite hmax
  filter_upwards [(tendsto_add_atTop_nat 3).eventually hspec,
    (tendsto_add_atTop_nat 1).eventually hw,
    hfinite s hs ε hε' l b hl hlx hxb] with k hvol hover hlower
  intro K H r hr origin
  let e := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
  let V := hermitianEigenbasisUnitary H.2.isHermitian
  have hK : 0≤(K:ℝ) := Nat.cast_nonneg _
  have hrK : r≤K := by
    have h := hr.trans (mul_le_mul_of_nonneg_right (min_le_right c 1) hK)
    simpa only [one_mul,Nat.cast_le] using h
  have hbound := hvol _ e V r hrK (by
    intro C hC B i j
    apply (sq_le_sq₀ (norm_nonneg _) ha.le).mp
    apply hover C _ B i j
    have hh := ((Nat.cast_le (α:=ℝ)).mpr hC).trans
      (hr.trans (mul_le_mul_of_nonneg_right (min_le_left c 1) hK))
    change (C.gateCount:ℝ) ≤ c*(((k+1:ℕ):ℝ)+2)
    rwa [show (((k+1:ℕ):ℝ)+2)=(K:ℝ) by dsimp only [K]; push_cast; ring])
  have hup := clock_upper e H (maximallyProjectiveEnergy_equiv e.symm (hmax k)) r (s K) ε origin hbound
  filter_upwards [hup,eventually_ge_atTop (2*(2:ℝ)^(((2:ℕ)^K)^m)),eventually_ge_atTop (0:ℝ)] with T hu ht ht'
  exact ⟨((hlower 0 (Nat.zero_le _) (origin T)).1 T ht).1.trans_le (empty_fraction H r (s K) ε (origin T) T ht'),hu⟩

#print axioms gaussian_layer_occupation
end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
