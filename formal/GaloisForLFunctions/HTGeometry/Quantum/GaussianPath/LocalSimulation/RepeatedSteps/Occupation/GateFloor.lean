import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.RepeatedSteps.Occupation.PhysicalClocks
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.RepeatedSteps.Occupation.ScalarAlignment

/-! # Reproducing half a long record requires exponentially many gates per step -/

open Set Filter MeasureTheory Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
open SharpOccupation
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

private theorem missing_coordinate {x : ℝ} (hx : 0≤x) (hsmall : x<1/4) {d : ℕ} (hd : 0<d) :
    ((d:ℝ)+1)*x^d<1/2 := by
  have hcard : d+1≤2^d := by
    clear hd
    induction d with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have hp : (2*x)^d≤2*x := by
    simpa only [pow_one] using pow_le_pow_of_le_one (mul_nonneg (by norm_num) hx)
      (by linarith only [hsmall] : 2*x≤1) (show 1≤d from hd)
  calc ((d:ℝ)+1)*x^d ≤ (2:ℝ)^d*x^d := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hx _)
       _ = (2*x)^d := (mul_pow ..).symm
       _ < 1/2 := hp.trans_lt (by linarith only [hsmall])

/-- For every prefix, fitting at least half the observations at physical
error one tenth with powers of a single step forces 16 times its gate
count to be at least the Hilbert dimension minus two. The threshold is
uniform over the starting time, alignment, and every clock in the compact set. -/
theorem gaussian_half_record_gate_floor :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let K := k+3
      let H : selfAdjoint (Reg K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      ∀ S : Set ℝ, IsCompact S → 0∉S → ∀ᶠ M in atTop, ∀ τ∈S, ∀ (C : TwoQubitCircuit K)
        (a : ℝ) (B : unitary (Reg K)), 1/2≤powerFrequency H a τ C.eval B (1/10) M →
          2^K-2≤C.gateCount*16 := by
  have he : (1/10:ℝ)∈Ioo (0:ℝ) (Real.sqrt 2) := ⟨by norm_num,(Real.lt_sqrt (by norm_num)).mpr (by norm_num)⟩
  obtain ⟨harc,htol⟩ := physicalArc_spec he.1 he.2
  have hx : physicalArc (1/10)<1/4 := by
    by_contra! h
    have hmono := strictMonoOn_zeroGateArcTolerance.monotoneOn
      (show (1/4:ℝ)∈Icc 0 (1/2) by constructor <;> norm_num) ⟨harc.1.le,harc.2.le⟩ h
    have ht := three_mul_le_arcTolerance (by norm_num : (0:ℝ)≤1/4) (by norm_num)
    linarith only [ht,hmono,htol]
  filter_upwards [gaussian_power_occupation] with ω hw k
  intro K H S hS hz
  let s := (2^K-3)/16
  have hD : 3≤(2:ℕ)^K := (by decide : 3≤2^3).trans (Nat.pow_le_pow_right (by decide) (show 3≤k+3 by omega))
  have hd : 0<2^K-2-s*16 := by dsimp only [s]; omega
  have hh := hw k S hS hz s (1/10) he (1/2) (missing_coordinate harc.1.le hx hd)
  filter_upwards [hh] with M hm τ hτ C a B hfit
  by_contra! hlt
  have hs : C.gateCount ≤ s := by dsimp only [s]; omega
  exact (hm τ hτ C hs a B).not_ge hfit

/-- At any prescribed origin the empty step can attain every strict lower
bound on the Haar scalar fraction by a single initial alignment. The
alignment may itself be taken from the same physical trajectory. -/
theorem gaussian_alignment_floor :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let K := k+3
      let H : selfAdjoint (Reg K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      ∀ (a τ : ℝ) (M : ℕ) (e b : ℝ), e∈Ioo (0:ℝ) (Real.sqrt 2) →
        b<zeroGateArcDensity (2^K) (physicalArc e) →
        ∃ v : ℝ, b<powerFrequency H a τ 1 ⟨unitaryEvolution H.val v,unitaryEvolution_mem_unitary H.2 v⟩ e M := by
  classical
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hω k
  intro K H a τ M e b he hb
  obtain ⟨u,_,hu⟩ := scalar_record_floor H (hω k) τ a M he hb
  let B : unitary (Reg K) := ⟨unitaryEvolution H.val (a-u),unitaryEvolution_mem_unitary H.2 _⟩
  refine ⟨a-u,hu.trans_le ?_⟩
  unfold powerFrequency
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Nat.count_mono_left
  rintro j _ ⟨c,hc,hfit⟩
  refine ⟨c,hc,?_⟩
  simp only [OneMemClass.coe_one,one_pow,one_mul] at hfit ⊢
  change ‖unitaryEvolution H.val (a+(j:ℝ)*τ)-c • B.val‖≤e
  have hU := unitaryEvolution_sub_mul H (a+(j:ℝ)*τ) (a-u)
  rw [show a+(j:ℝ)*τ-(a-u)=u+(j:ℝ)*τ by ring] at hU
  rw [←hU]
  have h := CStarRing.norm_mul_mem_unitary (unitaryEvolution H.val (u+(j:ℝ)*τ)-c • (1:Reg K)) B.2
  rw [Matrix.sub_mul,Matrix.smul_mul,one_mul] at h
  exact h.le.trans hfit

#print axioms gaussian_half_record_gate_floor
#print axioms gaussian_alignment_floor
end
end GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
