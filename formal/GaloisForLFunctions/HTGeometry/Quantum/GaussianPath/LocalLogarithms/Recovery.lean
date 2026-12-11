import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalLogarithms.ConservedOperators
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalLogarithms.BondLaw
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.FiniteWindows
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.NoncontextualDynamics
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.FluxOccupation.Variance
import GaloisForLFunctions.HTGeometry.MixedPeriodicCarrierObstruction
import GaloisForLFunctions.HTGeometry.ProjectiveContinuousCircuitConeLaw
import GaloisForLFunctions.HTGeometry.PathShellPatchTransport

/-! # Unique static local generator at every nonzero observation -/
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.LocalLogarithms
open PauliDegree
noncomputable section

private theorem shell_injective (n : ℕ) : Function.Injective (pathHamiltonianLM n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  change pathHamiltonian u=0 at hu
  have h := (FluxOccupation.path_spectral_moments u).2
  rw [sum_sq_eigenvalues_eq_trace_sq_re,hu,zero_pow (by decide : 2≠0),Matrix.trace_zero,Complex.zero_re] at h
  have hs := (mul_eq_zero.mp h.symm).resolve_left (by positivity)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i))).mp hs
  apply WithLp.ofLp_injective 2
  funext i
  exact sq_eq_zero_iff.mp (hz i (Finset.mem_univ i))

private theorem linear_of_affine {n : ℕ} (u v : PathShell n) {a b : ℝ}
    (h : pathHamiltonian v=a • pathHamiltonian u+b • (1 : Mat (n+2))) :
    pathHamiltonian v=a • pathHamiltonian u := by
  have ht := congrArg Matrix.trace h
  rw [trace_pathHamiltonian_zero,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,
    trace_pathHamiltonian_zero,smul_zero,zero_add,Matrix.trace_one,Complex.real_smul] at ht
  have hb : b=0 := by
    exact_mod_cast (mul_eq_zero.mp ht.symm).resolve_right (by exact_mod_cast Fintype.card_pos.ne')
  simpa only [hb,zero_smul,add_zero] using h

private theorem same_date {K : ℕ} (H : selfAdjoint (Mat K))
    (hi : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) (hK : 3 ≤ Fintype.card (Config K))
    (a t : ℝ) (z : ℂ) (h : unitaryEvolution H.val a=z • unitaryEvolution H.val t) : a=t := by
  by_contra ht
  apply UntouchedSites.no_scalar_time (fun _ => false) hK H hi (sub_ne_zero.mpr ht) z
  let U := unitaryEvolution H.val t
  have hU : U*star U=1 := (unitaryEvolution_mem_unitary H.2 t).2
  calc
    _ = (unitaryEvolution H.val (a-t)*U)*star U := by rw [mul_assoc,hU,mul_one]
    _ = z • (1 : Mat K) := by rw [unitaryEvolution_sub_mul H a t,h,Matrix.smul_mul,hU]

/-- Almost surely, on every prefix of at least five sites, an exact
projective observation at any nonzero laboratory time uniquely recovers
all integrated onsite and nearest-neighbour Pauli coefficients. -/
theorem gaussian_unique_local_logarithm :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, 2 ≤ k →
      let u := pathPauliDisorderShell ω (k+1)
      ∀ t : ℝ, t≠0 → ∀ v : PathShell (k+1), ∀ z : ℂ, ‖z‖=1 →
        unitaryEvolution (pathHamiltonian v) 1=z • unitaryEvolution (pathHamiltonian u) t →
        v=t • u := by
  filter_upwards [gaussian_conserved_operators,gaussian_local_centralizer,
    gaussian_path_all_prefixes_maximally_projective] with ω hobs hcent hspec k hk
  intro u t ht v z hz he
  let G := pathHamiltonian v
  let H : selfAdjoint (Mat (k+3)) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
  have hc : Commute G (unitaryEvolution G 1) := (((Commute.refl G).smul_right (-Complex.I)).smul_right (1:ℝ)).exp_right
  have hc' : unitaryEvolution H.val t*G=G*unitaryEvolution H.val t := by
    have hh := hc.symm.eq
    rw [show unitaryEvolution G 1=z • unitaryEvolution H.val t from he,Matrix.smul_mul,Matrix.mul_smul] at hh
    exact (smul_right_injective _ (norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero))) hh
  have hcom := (hobs k 2 (by omega) G (path_degree v) t ht).mp hc'
  obtain ⟨a,b,ha⟩ := hcent k v hcom
  have hg := linear_of_affine u v ha
  have hh : unitaryEvolution H.val a=z • unitaryEvolution H.val t := by
    rwa [hg,unitaryEvolution_smul_one] at he
  have hsize : 3 ≤ Fintype.card (Config (k+3)) := by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact (by norm_num : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have ha' := same_date H (hspec k) hsize a t z hh
  apply shell_injective _
  rw [map_smul,←ha']
  exact hg

#print axioms gaussian_unique_local_logarithm
end
end GaloisForLFunctions.HTGeometry.LocalLogarithms
