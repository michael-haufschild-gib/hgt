import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.PowerTrace
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.IsolatedFields.Overlap
import GaloisForLFunctions.HTGeometry.FiniteHorizonCStarPerturbationLaw

/-! # Interleaved circuit powers on nearly isolated longitudinal spins -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
open private inserted_powers supported_pow from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.PowerTrace
open private packet_trace from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.IsolatedFields.TraceFactor
noncomputable section
private abbrev Reg (n : ℕ) := Matrix (Fin n→Bool) (Fin n→Bool) ℂ
local instance {n : ℕ} : CStarAlgebra (Reg n) := {}

/-- A reference spin untouched by any circuit factor contributes cos(pt)
to the normalized trace of the whole p-fold interleaving. -/
private theorem reference_power {n : ℕ} (u : PathShell n) (S : Finset (Fin (n+2)))
    (C : TwoQubitCircuit (n+2)) (hd : Disjoint S C.touchedSites) (t : ℝ) (p : ℕ) :
    ‖regTrace ((C.eval.valᴴ*unitaryEvolution (pathHamiltonian (fieldReference u S)) t)^p)‖ ≤
      |Real.cos (p*t)|^S.card := by
  let z := longitudinalPacket S 1
  let A := unitaryEvolution (pathHamiltonianOnSites Sᶜ u) t
  let B := unitaryEvolution (pathHamiltonianOnSites S z) t
  let W := C.eval.valᴴ*A
  have hC := C.isSiteSupported_touchedSites.mono (show C.touchedSites ⊆ Sᶜ from
    fun _ hi => mem_compl.mpr (fun hs => disjoint_left.mp hd hs hi))
  have hA := isSiteSupported_unitaryEvolution (pathHamiltonianOnSites_isSiteSupported Sᶜ u) t
  have hB := isSiteSupported_unitaryEvolution (pathHamiltonianOnSites_isSiteSupported S z) t
  have hW : IsSiteSupported Sᶜ W := hC.conjTranspose.matrix_mul hA
  have htr : regTrace (B^p)=(Real.cos (p*t):ℂ)^S.card := by
    dsimp only [B,z,regTrace]
    rw [longitudinalPacket_restriction]
    have hp : (unitaryEvolution (pathHamiltonian (longitudinalPacket S 1)) t)^p =
        unitaryEvolution (pathHamiltonian (longitudinalPacket S 1)) (p*t) := exp_real_smul_pow _ _ _
    rw [hp,packet_trace,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,
      mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num : (2:ℂ)≠0))]
  have hU : W∈unitary _ := mul_mem (Unitary.star_mem C.eval.property)
    (unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonianOnSites _ _) t)
  rw [fieldReference_generator,unitaryEvolution_pathHamiltonianPacketReference disjoint_compl_left,←mul_assoc]
  change ‖regTrace ((W*B)^p)‖≤_
  rw [(commute_of_isSiteSupported_disjoint disjoint_compl_left hW hB).mul_pow,
    disjoint_regTrace disjoint_compl_left (supported_pow hW p) (supported_pow hB p),htr,
    norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (by positivity) (norm_regTrace_le_one ((unitary _).pow_mem hU p))

/-- Replacing the actual couplings costs at most p times their RMS perturbation. -/
theorem isolated_interleaved_power {n : ℕ} (u : PathShell n) (S : Finset (Fin (n+2)))
    (C : TwoQubitCircuit (n+2)) {δ : ℝ} (hδ : 0≤δ) (hs : ∀ i∈S, isolatedLongitudinalSite u 1 δ i)
    (hd : Disjoint S C.touchedSites) (t : ℝ) (p : ℕ) :
    ‖regTrace ((C.eval.valᴴ*unitaryEvolution (pathHamiltonian u) t)^p)‖ ≤
      |Real.cos (p*t)|^S.card+ |(p:ℝ)*t| *δ*Real.sqrt (21*S.card) := by
  let v := fieldReference u S
  let F (w : PathShell n) := regTrace ((C.eval.valᴴ*unitaryEvolution (pathHamiltonian w) t)^p)
  have hh := inserted_powers u v t p C.eval.valᴴ (Unitary.star_mem C.eval.2)
  have he := Real.sqrt_le_sqrt (fieldReference_energy u S hs)
  rw [Real.sqrt_mul (by positivity : (0:ℝ)≤21*S.card),Real.sqrt_sq hδ] at he
  have hdist : ‖F u-F v‖≤(p:ℝ)*(|t| *(Real.sqrt (21*S.card)*δ)) :=
    hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (abs_nonneg _)) (Nat.cast_nonneg _))
  have hfac : ‖F v‖≤_ := reference_power u S C hd t p
  change ‖F u‖≤_
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p)]
  have herr : (p:ℝ)*(|t| *(Real.sqrt (21*S.card)*δ))=p* |t| *δ*Real.sqrt (21*S.card) := by ring
  linarith only [norm_sub_norm_le (F u) (F v),hdist,hfac,herr]

#print axioms isolated_interleaved_power
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
