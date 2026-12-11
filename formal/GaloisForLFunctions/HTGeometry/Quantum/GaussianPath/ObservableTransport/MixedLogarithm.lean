import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ObservableTransport.GaussianRank
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalLogarithms.Recovery

/-! # Exact simulation by one static local pulse and a circuit -/
open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ObservableTransport
open LocalLogarithms.PauliDegree
open SpectralJets.SelectedDates SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
open private linear_of_affine shell_injective from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalLogarithms.Recovery
noncomputable section

private theorem pulse_entries {n : ℕ} (v : PathShell n) {B : Type} [Field B] [Algebra B ℂ]
    (K : IntermediateField B ℂ) (hI : Complex.I∈K) :
    let f (i) : ℂ := v (pathCoeffEquiv n i)
    EntriesIn (IntermediateField.adjoin K (range f)) (pathHamiltonian v) := by
  intro f i j
  let F := IntermediateField.adjoin K (range f)
  let e := qubitConfigFin (n+2)
  have hh := congrFun (congrFun (reindex_pathHamiltonian v) (e i)) (e j)
  have he : pathHamiltonian v i j=spectralEnsembleMatrix (chainPauliFin (n+2))
      (fun a => v (pathCoeffEquiv n a)) (e i) (e j) := by
    simpa only [Matrix.reindex_apply,Matrix.submatrix_apply,e,Equiv.symm_apply_apply] using hh
  rw [he]
  exact AlgebraicTimes.pauli_entries_mem F (F.algebraMap_mem (⟨_,hI⟩:K)) _ _
    (fun a => IntermediateField.subset_adjoin _ _ (mem_range_self a)) _ _

/-- A circuit with too few free entries to transport a nonconserved
local Hamiltonian cannot save any integrated coupling in an exact
one-pulse simulation. Its unitary can then contribute only the global phase. -/
theorem gaussian_mixed_local_logarithm :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let N := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let M := Fintype.card (ChainLabel N)
      let U := unitaryEvolution (pathHamiltonian u)
      ∀ t : ℝ, t≠0 → ∀ v : PathShell (k+1), ∀ C : TwoQubitCircuit N,
        2*(M+C.gateCount*16+1)<2^(N-3) → ∀ z : ℂ, ‖z‖=1 →
          U t=z • (C.eval.val*unitaryEvolution (pathHamiltonian v) 1) →
          v=t • u ∧ z • C.eval.val=1 := by
  filter_upwards [gaussian_transport_low_degree,LocalLogarithms.gaussian_local_centralizer,
    RelativeMultiplicity.gaussian_all_date_circuit_multiplicity] with ω htran hcentral hres k
  intro N u M U t ht v C hcount z _ hfit
  let G := pathHamiltonian v
  let H : selfAdjoint (Mat N) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
  let V := unitaryEvolution G 1
  let x := fun i => u (pathCoeffEquiv (k+1) i)
  let K := algebraicClosure (sampledField ℚ x) ℂ
  let f (i) : ℂ := v (pathCoeffEquiv (k+1) i)
  have hI : Complex.I∈K := (AlgebraicTimes.frozen_matrix_entries k ω).1
  have hv : Commute G V := (((Commute.refl G).smul_right (-Complex.I)).smul_right (1:ℝ)).exp_right
  have hInv : (C.eval⁻¹).val*C.eval.val=1 := (Unitary.mem_iff.mp C.eval.2).1
  have hact : U t*G=(C.eval.val*G*(C.eval⁻¹).val)*U t := by
    rw [hfit,Matrix.smul_mul,Matrix.mul_smul]
    change z • ((C.eval.val*V)*G)=z • ((C.eval.val*G*(C.eval⁻¹).val)*(C.eval.val*V))
    apply congrArg (fun X : Mat N => z • X)
    calc
      _ = C.eval.val*(G*V) := by rw [mul_assoc,hv.eq]
      _ = (C.eval.val*G)*(((C.eval⁻¹).val*C.eval.val)*V) := by rw [hInv,one_mul,mul_assoc]
      _ = _ := by simp only [mul_assoc]
  have hcomm := htran k M 2 f G (path_degree v) (pulse_entries v K hI) t ht C hcount hact
  obtain ⟨a,b,ha⟩ := hcentral k v hcomm
  have hg := linear_of_affine u v ha
  have he : U t=z • (C.eval.val*U a) := by rwa [hg,unitaryEvolution_smul_one] at hfit
  have hU : U a*star (U a)=1 := (unitaryEvolution_mem_unitary H.2 a).2
  have hlag : U (t-a)=z • C.eval.val := calc
    _ = (U (t-a)*U a)*star (U a) := by rw [mul_assoc,hU,mul_one]
    _ = U t*star (U a) := congrArg (fun X : Mat N => X*star (U a)) (unitaryEvolution_sub_mul H t a)
    _ = _ := by rw [he,Matrix.smul_mul,mul_assoc,hU,mul_one]
  have hat : t=a := by
    by_contra hn
    have h := (hres k (t-a) (sub_ne_zero.mpr hn) C).1 z
    change 2^N-2 ≤ C.gateCount*16+1+(U (t-a)-z • C.eval.val).rank at h
    rw [hlag,sub_self,Matrix.rank_zero] at h
    have hl : 2^(N-3) ≤ 2^N := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le ..)
    have hdim : 8 ≤ 2^N := Nat.pow_le_pow_right (n:=2) (by decide) (show 3≤N by dsimp only [N]; omega)
    omega
  refine ⟨shell_injective _ ?_,?_⟩
  · rw [map_smul,hat]; exact hg
  · rw [←hlag,hat,sub_self]
    simp only [U,unitaryEvolution,zero_smul,NormedSpace.exp_zero]

#print axioms gaussian_mixed_local_logarithm
end
end GaloisForLFunctions.HTGeometry.ObservableTransport
