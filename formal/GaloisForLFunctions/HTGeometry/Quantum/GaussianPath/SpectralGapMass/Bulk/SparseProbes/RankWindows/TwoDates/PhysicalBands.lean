import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.TwoDates.PhysicalTranslation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.UniformRank

/-! # Sharp rank threshold for a shared unitary at separated physical dates -/

open Matrix Set Real Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows.TwoDates
open private evolution from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.TwoDates.PhysicalTranslation
open private phase_unitary from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AngularError.Products
noncomputable section

/-- Physical update including the independently chosen comparison phase. -/
def update {N : ℕ} (C : TwoQubitCircuit N) (z : ℂ) (hz : ‖z‖=1) :
    unitary (Matrix (Fin N→Bool) (Fin N→Bool) ℂ) := ⟨_,phase_unitary C.eval.2 hz⟩

/-- On every bounded range of lags above the inverse-root scale, the two
rank allowances can be divided arbitrarily. The sum has sharp threshold
`(1−4a/π)D`, uniformly over origins and sufficiently sparse circuit updates. -/
theorem gaussian_two_date_bands (T : ℝ) {a η : ℝ} (ha : a∈Ioo (0:ℝ) (π/4)) (hη : 0<η) :
    ∃ A c : ℝ, 0<A ∧ 0<c ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let H : selfAdjoint (Matrix (Fin (n+2)→Bool) (Fin (n+2)→Bool) ℂ) :=
        ⟨_,isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω n)⟩
      ∀ (v t : ℝ), A≤(n+2:ℕ)*t^2 → |t|≤T → ∀ C : TwoQubitCircuit (n+2),
      (C.gateCount:ℝ)≤c*(n+2:ℕ) → ∀ (z : ℂ) (hz : ‖z‖=1) (r s : ℕ),
      let θ := 1-4*a/π
      let D := (2:ℝ)^(n+2)
      (twoDateFit H v t (update C z hz) r s (2*sin a) → (θ-η)*D<((r+s:ℕ):ℝ)) ∧
      ((θ+η)*D≤((r+s:ℕ):ℝ) → twoDateFit H v t (update C z hz) r s (2*sin a)) := by
  have hangle : 4*a∈Ioo (0:ℝ) π := ⟨by linarith only [ha.1],by linarith only [ha.2]⟩
  obtain ⟨A,c,hA,hc,h⟩ := gaussian_uniform_tail_rank T hangle hη
  refine ⟨A,c,hA,hc,?_⟩
  filter_upwards [h] with ω hw
  filter_upwards [hw] with n hn
  intro H v t ht hT C hC z hz r s θ D
  let U := relativeUnitary (pathPauliDisorderShell ω n) C t z hz
  let k := tailRank U (2*sin (2*a))
  have hk := abs_lt.mp (hn t ht hT C hC z hz)
  rw [show 4*a/2=2*a by ring] at hk
  change -η<(k:ℝ)/D-θ ∧ (k:ℝ)/D-θ<η at hk
  have hiff : twoDateFit H v t (update C z hz) r s (2*sin a) ↔ k≤r+s :=
    physical_pair_iff H v t _ r s ha.1.le (by linarith only [ha.2])
  have hD : 0<D := by dsimp only [D]; positivity
  refine ⟨fun hf => ((lt_div_iff₀ hD).mp (by linarith only [hk.1] : θ-η<(k:ℝ)/D)).trans_le
    (Nat.cast_le.mpr (hiff.mp hf)),fun hr => hiff.mpr ((Nat.cast_le (α:=ℝ)).mp ?_)⟩
  exact ((div_lt_iff₀ hD).mp (by linarith only [hk.2] : (k:ℝ)/D<θ+η)).le.trans hr

#print axioms gaussian_two_date_bands
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows.TwoDates
