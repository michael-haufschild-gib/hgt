import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.CorrectedPairs.DistinctValues
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics.CircuitWindings.PhaseExtraction
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.RelativeMultiplicity.PhysicalContacts.PhysicalRank

/-! # Algebraic cost of correcting the phases of all energy lines -/
open Matrix Set MeasureTheory
open scoped ComplexConjugate Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.CorrectedPairs
open PhaseBoundary.FiniteCertificates.SpectralCoordinates
open SpectralJets.SelectedDates SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics.CircuitWindings
open SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
noncomputable section

/-- The diagonal of the circuit in the energy basis. Eigenvector phases cancel. -/
def lineValue {N : ℕ} (H : selfAdjoint (PrecisionReturns.Register N))
    (C : TwoQubitCircuit N) (i : Fin N→Bool) : ℂ :=
  let V := hermitianEigenbasisUnitary H.2.isHermitian
  (V⁻¹*C.eval*V).val i i

private theorem diagonal_mem {B I : Type} [Field B] [Algebra B ℂ] [Fintype I] [DecidableEq I]
    (K : IntermediateField B ℂ) (F : IntermediateField K ℂ) {M : Matrix I I ℂ} (h : M.IsHermitian)
    (hh : EntriesIn K M) (he : ∀ i, (h.eigenvalues i:ℂ)∈K) (hi : Function.Injective h.eigenvalues)
    (U : unitary (Matrix I I ℂ)) (hU : EntriesIn F U.val) (i : I) :
    let V := hermitianEigenbasisUnitary h
    (V⁻¹*U*V).val i i∈F := by
  intro V
  change ∑ b, (∑ a, (V⁻¹).val i a*U.val a b)*V.val b i∈F
  simp only [Finset.sum_mul]
  refine F.sum_mem fun b _ => F.sum_mem fun a _ => ?_
  rw [show (V⁻¹).val i a*U.val a b*V.val b i=U.val a b*(V.val b i*(V⁻¹).val i a) by ring]
  exact F.mul_mem (hU a b) (F.algebraMap_mem (⟨_,projector_weight_mem K h hh he hi b a i⟩:K))

/-- Squaring the phase of a nonzero matrix entry removes its magnitude
using only rational operations on that entry and its conjugate. -/
private theorem unitPhase_sq {F : Type*} [Field F] [Algebra F ℂ] (L : IntermediateField F ℂ) {z : ℂ}
    (hz : z∈L) (hc : conj z∈L) : (unitPhase z)^2∈L := by
  by_cases h0 : z=0
  · simp [h0,unitPhase]
  let p := unitPhase z
  have hp : ((‖z‖:ℝ):ℂ)*p=z := Complex.norm_mul_exp_arg_mul_I z
  have hconj : ((‖z‖:ℝ):ℂ)*conj p=conj z := by
    simpa only [map_mul,Complex.conj_ofReal] using congrArg conj hp
  have hunit : p*conj p=1 := by
    rw [Complex.mul_conj,←Complex.sq_norm,show ‖p‖=1 from norm_unitPhase z]
    norm_num
  have hn : conj z≠0 := fun h => h0 (by simpa only [Complex.conj_conj,map_zero] using congrArg conj h)
  have heq : p^2=z/conj z := (eq_div_iff hn).mpr (calc
    p^2*conj z=((‖z‖:ℝ):ℂ)*p*(p*conj p) := by rw [←hconj]; ring
    _ = z := by rw [hunit,mul_one,hp])
  exact heq.symm ▸ L.div_mem hz hc

private theorem conjugate_inv {G : Type*} [Group G] (V U : G) :
    V⁻¹*U⁻¹*V=(V⁻¹*U*V)⁻¹ := by simp only [_root_.mul_inv_rev,inv_inv,mul_assoc]

/-- Sixteen generators per gate suffice for all squared diagonal unit phases
in the energy basis, including for a circuit chosen from the disorder. -/
theorem squared_corrections_field (k : ℕ) (ω : PathPauliDisorder) :
    let N := k+3
    let H : selfAdjoint (PrecisionReturns.Register N) :=
      ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
    let x := fun i => pathPauliDisorderShell ω (k+1) (pathCoeffEquiv (k+1) i)
    let K := algebraicClosure (sampledField ℚ x) ℂ
    Function.Injective H.2.isHermitian.eigenvalues → ∀ C : TwoQubitCircuit N, ∃ F : IntermediateField K ℂ,
      Algebra.trdeg K F ≤ ((C.gateCount*16:ℕ):Cardinal) ∧ ∀ i, (unitPhase (lineValue H C i))^2∈F := by
  intro N H x K hi C
  obtain ⟨_,hMat,hEn⟩ := AlgebraicTimes.frozen_matrix_entries k ω
  obtain ⟨g,hg⟩ := C.exists_sixteenGenerators_eval_entries (K:=K)
  let F := IntermediateField.adjoin K (range g)
  have hF : Algebra.trdeg K F ≤ ((C.gateCount*16:ℕ):Cardinal) := by
    simpa only [Cardinal.mk_fin] using trdeg_intermediateFieldAdjoin_range_le (F:=K) g
  have hsub : Algebra.adjoin K (range g)≤F.toSubalgebra := Algebra.adjoin_le (IntermediateField.subset_adjoin K _)
  have hC : EntriesIn F C.eval.val := fun i j => hsub (hg i j)
  let V := hermitianEigenbasisUnitary H.2.isHermitian
  have hval (i) : lineValue H C i∈F := diagonal_mem K F H.2.isHermitian hMat hEn hi C.eval hC i
  have hconj (i) : conj (lineValue H C i)∈F := by
    have hInv : EntriesIn F (C.eval⁻¹).val := by
      have hinv : C.eval.val⁻¹=(C.eval⁻¹).val :=
        Matrix.inv_eq_left_inv (Unitary.mem_iff.mp C.eval.2).1
      exact hinv ▸ hC.inv
    have h := diagonal_mem K F H.2.isHermitian hMat hEn hi C.eval⁻¹ hInv i
    have hid := conjugate_inv V C.eval
    change (V⁻¹*C.eval⁻¹*V).val i i∈F at h
    rw [hid] at h
    exact h
  exact ⟨F,hF,fun i => unitPhase_sq F (hval i) (hconj i)⟩

/-- At any nonzero date an arbitrary circuit can identify at most
sixteen energy lines per gate, plus one, even after antipodal corrected
phases are identified. -/
theorem gaussian_corrected_phase_rank :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let N := k+3
      let H : selfAdjoint (PrecisionReturns.Register N) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      ∀ t : ℝ, t≠0 → ∀ C : TwoQubitCircuit N,
        let q (i : Fin N→Bool) := anchorPhase H.2.isHermitian.eigenvalues i t / unitPhase (lineValue H C i)
        2^N≤16*C.gateCount+1+(Finset.univ.image (fun i => (q i)^2)).card := by
  filter_upwards [gaussian_all_date_phase_rank,gaussian_path_all_prefixes_maximally_projective] with ω hind hspec k
  intro N H t ht C q
  let x := fun i => pathPauliDisorderShell ω (k+1) (pathCoeffEquiv (k+1) i)
  let K := algebraicClosure (sampledField ℚ x) ℂ
  obtain ⟨b,σ,hi⟩ := hind k (2*t) (mul_ne_zero two_ne_zero ht)
  obtain ⟨F,hF,hcF⟩ := squared_corrections_field k ω (hspec k).injective C
  let p (i) := anchorPhase H.2.isHermitian.eigenvalues i (2*t)
  let c (i) := (unitPhase (lineValue H C i))^2
  have hc (i) : c i≠0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have bound := corrected_class_count F hF p c (fun _ => Complex.exp_ne_zero _) hc
    hcF b σ hi.algebraicClosure
  have hfunc : (fun i => p i/c i)=(fun i => (q i)^2) := by
    funext i
    rw [div_pow]
    congr 1
    change Complex.exp _=(Complex.exp _)^2
    rw [pow_two,←Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfunc] at bound
  have hn : 2≤(2:ℕ)^N := (by norm_num : 2≤2^3).trans (Nat.pow_le_pow_right (by norm_num) (by dsimp only [N]; omega))
  have arithmetic (n a d : ℕ) (hn : 2≤n) (h : n-2+1≤a*16+d) : n≤16*a+1+d := by omega
  exact arithmetic (2^N) C.gateCount _ hn bound

#print axioms gaussian_corrected_phase_rank
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.CorrectedPairs
