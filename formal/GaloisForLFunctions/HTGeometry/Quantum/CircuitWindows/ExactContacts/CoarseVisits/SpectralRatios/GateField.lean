import GaloisForLFunctions.HTGeometry.SpectralTorusContinuousCircuitHardnessLaw
import GaloisForLFunctions.HTGeometry.StateFieldTrdeg
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! # A field containing the entire spectrum of a physical gate circuit -/

open Matrix Set
namespace GaloisForLFunctions.HTGeometry.ExactContacts.CoarseVisits
noncomputable section

private theorem algebraic_spectral_point {I : Type} [Fintype I] [DecidableEq I]
    (E : IntermediateField ℚ ℂ) (M : Matrix I I ℂ) (hm : ∀ i j, M i j ∈ E)
    {z : ℂ} (hz : z ∈ spectrum ℂ M) : IsAlgebraic E z := by
  let A : Matrix I I E := fun i j => ⟨M i j,hm i j⟩
  have heq : A.map (algebraMap E ℂ)=M := rfl
  refine ⟨A.charpoly,A.charpoly_monic.ne_zero,?_⟩
  have h := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
  rw [←heq,Matrix.charpoly_map] at h
  simpa only [Polynomial.IsRoot,Polynomial.eval_map,Polynomial.aeval_def] using h

/-- All eigenvalues of the circuit lie in one field of transcendence degree
at most sixteen per physical gate. -/
theorem circuit_spectral_field {N : ℕ} (C : TwoQubitCircuit N) :
    ∃ F : IntermediateField ℚ ℂ, Algebra.trdeg ℚ F≤(C.gateCount*16:ℕ) ∧ spectrum ℂ C.eval.val⊆F := by
  obtain ⟨g,hg⟩ := C.exists_sixteenGenerators_eval_entries (K:=ℚ)
  let E := IntermediateField.adjoin ℚ (range g)
  let F := (algebraicClosure E ℂ).restrictScalars ℚ
  have incl : Algebra.adjoin ℚ (range g) ≤ E.toSubalgebra :=
    Algebra.adjoin_le (IntermediateField.subset_adjoin ℚ (range g))
  have hroot (z : ℂ) (hz : z ∈ spectrum ℂ C.eval.val) : z ∈ F :=
    mem_algebraicClosure_iff.mpr (algebraic_spectral_point E _ (fun i j => incl (hg i j)) hz)
  refine ⟨F,?_,fun z hz => hroot z hz⟩
  calc
    Algebra.trdeg ℚ F ≤ Cardinal.mk (Fin (C.gateCount*16)) :=
      trdeg_algebraicClosure_adjoin_range_le (K:=ℚ) g
    _ = _ := Cardinal.mk_fin _

#print axioms circuit_spectral_field
end
end GaloisForLFunctions.HTGeometry.ExactContacts.CoarseVisits
