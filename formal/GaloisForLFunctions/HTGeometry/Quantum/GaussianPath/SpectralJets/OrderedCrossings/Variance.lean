import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.UniformSpread
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.FluxOccupation.PathGaps
import Mathlib.Probability.Moments.Variance

/-! # Lower variance of balanced readings of the ordered Gaussian spectrum -/

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
noncomputable section

/-- Each ordered energy is square integrable under the actual prefix law.
Weyl continuity gives measurability, and the sum of absolute couplings
dominates every eigenvalue. -/
theorem ordered_memLp (n : ℕ) (i : Fin (2^(n+2))) :
    MemLp (fun ω => orderedLevels (pathPauliDisorderShell ω n) i) 2 pathPauliDisorderLaw := by
  let f (u : PathLabel n→ℝ) := orderedLevels (WithLp.toLp 2 u) i
  let L : ℝ≥0 := Fintype.card (PathLabel n)
  have hl : LipschitzWith L f := LipschitzWith.of_dist_le_mul fun u v => by
    rw [Real.dist_eq]
    exact ordered_box (WithLp.toLp 2 u) (WithLp.toLp 2 v) (ε:=dist u v)
      (fun l => by simpa only [Real.dist_eq] using dist_le_pi_dist u v l) i
  have hmeas := hl.continuous.measurable.comp (BlockDilations.prefix_measure n).measurable
  have hcoord (l : PathLabel n) : MemLp (fun ω => |pathPauliDisorderShell ω n l|) 2 pathPauliDisorderLaw := by
    have hp := (measurePreserving_eval (fun _ : PathLabel n => gaussianReal 0 1) l).comp
      (BlockDilations.prefix_measure n)
    have hh : MemLp (fun ω => pathPauliDisorderShell ω n l) 2 pathPauliDisorderLaw :=
      (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving hp
    simpa only [Real.norm_eq_abs] using hh.norm
  apply (memLp_finsetSum univ fun l _ => hcoord l).mono' hmeas.aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  let u := pathPauliDisorderShell ω n
  let q := (qubitConfigFin (n+2)).symm
  let E := (isSelfAdjoint_pathHamiltonian u).isHermitian.eigenvalues
  exact FluxOccupation.path_abs_energy u (q (Tuple.sort (E ∘ q) i))

/-- An explicit lower bound on the variance of every balanced ℓ¹-unit
linear reading. The bound is independent of the charge. -/
theorem balanced_variance (n : ℕ) (c : Fin (2^(n+2))→ℝ) (hc : ∑ i,c i=0) (hn : ∑ i,|c i|=1) :
    let D := (2:ℝ)^(n+2)
    let p := Fintype.card (PathLabel n)
    let B := (n+1:ℕ)*(2^(n+1):ℝ)^2+1
    let F : ℝ := 1/(D*(D-1)*(16*((n+1:ℕ):ℝ)^2*B))
    let h : ℝ := min (1/2) (F/(2*(p:ℝ)))
    (F/2)^2*((2*gaussianDensityFloor)*h)^p ≤
      variance (fun ω => ∑ i,c i*orderedLevels (pathPauliDisorderShell ω n) i) pathPauliDisorderLaw := by
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
  intro D p B F h
  let Y (ω : PathPauliDisorder) := ∑ i,c i*orderedLevels (pathPauliDisorderShell ω n) i
  let z := ∫ ω,Y ω ∂pathPauliDisorderLaw
  have hY : MemLp Y 2 pathPauliDisorderLaw :=
    memLp_finsetSum univ fun i _ => (ordered_memLp n i).const_mul (c i)
  have hI : Integrable (fun ω => (Y ω-z)^2) pathPauliDisorderLaw :=
    (hY.sub (memLp_const z)).integrable_sq
  have hD : 1≤D := one_le_pow₀ (by norm_num)
  have hF : 0≤F/2 := by
    have hd := sub_nonneg.mpr hD
    have hh : 0≤D := zero_le_one.trans hD
    dsimp only [F,B]
    positivity
  have hprob := uniform_gaussian_spread n c z hc hn
  apply (mul_le_mul_of_nonneg_left hprob (sq_nonneg _)).trans
  rw [variance_eq_integral hY.aestronglyMeasurable.aemeasurable]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _))
    (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun ω => sq_nonneg (Y ω-z)) hI ((F/2)^2))
  intro ω hω
  exact (pow_le_pow_left₀ hF hω.2 2).trans_eq (sq_abs _)

#print axioms balanced_variance
end
end GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
