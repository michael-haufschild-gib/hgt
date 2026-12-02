import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.DateTail
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.TimeGrids.Quadratic

/-! # A superlinear window excluding circuits of subextensive size -/

open Real MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
noncomputable section

/-- At all real dates through a constant times the sixty-fifth power
of the sixty-fourth root of K the original chain needs more than
cK two-qubit gates, starting at a deterministic constant date. -/
theorem gaussian_superlinear_window :
    ∃ τ>0, ∃ a>0, ∃ δ>0, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let q : ℝ := sizeRoot (n+2)
      ∀ t∈Icc a (δ*q^65), ∀ s : ℕ,
        HasProjectiveCircuitApproximation (n+2) (1/4) s
          (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t) → τ*K<(s:ℝ) := by
  obtain ⟨τ,hτ,a,ha,δ,hδ,E,hE,hp⟩ := gaussian_superlinear_date_tail
  let T (n : ℕ) := δ*(sizeRoot (n+2):ℝ)^65
  refine ⟨τ,hτ,a+1,by positivity,δ,hδ.1,continuum_floor_of_date_tail a τ ha T E ?_ hE hp⟩
  filter_upwards with n
  let K : ℝ := (n+2:ℕ)
  let q : ℝ := sizeRoot (n+2)
  obtain ⟨hq,hqlo,_⟩ := root_bounds (by omega : 0<n+2)
  have hqn : sizeRoot (n+2)≤n+2 := (Nat.le_pow (by decide : 0<64)).trans hqlo
  have hpoly : q^65≤K^2 := by
    rw [show (65:ℕ)=64+1 by decide,pow_succ,pow_two]
    exact mul_le_mul (by dsimp only [K,q]; exact_mod_cast hqlo)
        (by dsimp only [K,q]; exact_mod_cast hqn) (Nat.cast_nonneg _) (Nat.cast_nonneg (n+2))
  exact (mul_le_of_le_one_left (pow_nonneg (Nat.cast_nonneg _) _) hδ.2).trans hpoly

#print axioms gaussian_superlinear_window
end
end GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
