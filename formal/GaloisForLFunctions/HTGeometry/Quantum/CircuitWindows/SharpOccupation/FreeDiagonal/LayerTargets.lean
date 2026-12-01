import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.ProductInputs.ArbitraryBases
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.PhysicalTolerance

/-! # Physical targets with one free diagonal in a prepared product basis -/

open Matrix MeasureTheory Set Metric
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
open SpanningDensity.ProductInputs (basisUnitary)
noncomputable section
private abbrev Bits (K : ℕ) := Fin K → Bool
private abbrev Reg (K : ℕ) := Matrix (Bits K) (Bits K) ℂ

/-- A physical circuit of the stated budget on an independently chosen
product basis. The scalar phase may be absorbed in the diagonal layer. -/
def frames (K s : ℕ) : Set (Reg K) :=
  (fun p : Reg K × (Fin K → unitaryGroup Bool ℂ) => p.1*(basisUnitary p.2).val) ''
    (phaseCircuitMatrixImageAtMost K s ×ˢ univ)

private theorem continuous_basis (K : ℕ) :
    Continuous (fun B : Fin K → unitaryGroup Bool ℂ => (basisUnitary B).val) := by
  apply continuous_matrix
  intro x y
  change Continuous (fun B : Fin K → unitaryGroup Bool ℂ => ∏ i, (B i).val (x i) (y i))
  apply continuous_finsetProd
  intro i _
  have he : Continuous (fun B : Fin K → unitaryGroup Bool ℂ => (B i).val) :=
    continuous_subtype_val.comp (continuous_apply i)
  exact he.matrix_elem (x i) (y i)

theorem compact_frames (K s : ℕ) : IsCompact (frames K s) :=
  ((isCompact_phaseCircuitMatrixImageAtMost K s).prod isCompact_univ).image
    (continuous_fst.mul ((continuous_basis K).comp continuous_snd))

/-- Two independently chosen frames, with one arbitrary diagonal layer between them. -/
def layerTargets (K r s : ℕ) : Set (Reg K) :=
  (fun p : Reg K × (Bits K → Circle) × Reg K =>
    p.1*diagonal (fun i => (p.2.1 i:ℂ))*star p.2.2) '' (frames K r ×ˢ univ ×ˢ frames K s)

theorem compact_targets (K r s : ℕ) : IsCompact (layerTargets K r s) := by
  apply ((compact_frames K r).prod (isCompact_univ.prod (compact_frames K s))).image
  apply Continuous.mul _ (continuous_snd.snd.star)
  apply Continuous.mul continuous_fst
  apply continuous_matrix
  intro i j
  by_cases h : i=j
  · subst j
    simp only [diagonal_apply_eq]
    fun_prop
  · simp only [diagonal_apply_ne _ h]
    exact continuous_const

theorem basis_one (K : ℕ) : (basisUnitary (fun _ : Fin K => 1)).val=1 :=
  finiteLocalMatrix_one

private theorem circuit_frame {K s : ℕ} {M : Reg K} (hM : M∈phaseCircuitMatrixImageAtMost K s) :
    M∈frames K s := ⟨(M,fun _ => 1),⟨hM,mem_univ _⟩,by simp only [basis_one,mul_one]⟩

theorem layer_contains_circuit {K r s : ℕ} {M : Reg K} (hM : M∈phaseCircuitMatrixImageAtMost K r) :
    M∈layerTargets K r s := by
  have hI : (1:Reg K)∈phaseCircuitMatrixImageAtMost K s := mem_phaseCircuitMatrixImageAtMost_iff.mpr
    ⟨1,norm_one,TwoQubitCircuit.one K,Nat.zero_le _,by simp [TwoQubitCircuit.one_eval]⟩
  refine ⟨(M,fun _ => 1,1),⟨circuit_frame hM,mem_univ _,circuit_frame hI⟩,?_⟩
  simp

theorem targets_nonempty (K r s : ℕ) : (layerTargets K r s).Nonempty :=
  (phaseCircuitMatrixImageAtMost_nonempty K r).mono (fun _ => layer_contains_circuit)

theorem phase_closed_target {K r s : ℕ} {M : Reg K} (hM : M∈layerTargets K r s)
    (z : ℂ) (hz : ‖z‖=1) : z • M∈layerTargets K r s := by
  obtain ⟨⟨W,w,V⟩,⟨hW,_,hV⟩,rfl⟩ := hM
  let q : Circle := ⟨z,by change dist z 0=1; rwa [dist_zero_right]⟩
  refine ⟨(W,fun i => q*w i,V),⟨hW,mem_univ _,hV⟩,?_⟩
  change W*diagonal (fun i => z*(w i:ℂ))*star V=_
  rw [show diagonal (fun i => z*(w i:ℂ))=z • diagonal (fun i => (w i:ℂ)) by
    ext i j
    by_cases h : i=j <;> simp [h],Matrix.mul_smul,Matrix.smul_mul]

/-- Fraction of a length-T observation with an actual physical fit. -/
def layerFraction {K : ℕ} (H : selfAdjoint (Reg K)) (r s : ℕ) (ε a T : ℝ) : ℝ :=
  volume.real ({t | ∃ M∈layerTargets K r s, ‖unitaryEvolution H.val t-M‖≤ε} ∩ Icc a (a+T))/T

#print axioms compact_targets
#print axioms phase_closed_target
end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
