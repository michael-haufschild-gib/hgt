import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.RelativeMultiplicity.PhysicalContacts.ProjectorFrame
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.RelativeMultiplicity.FieldRank
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ExactContacts.CoarseVisits.SpectralRatios.GateField

/-! # Rank of the residual against every physical circuit -/

open Matrix Module Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.RelativeMultiplicity
noncomputable section
variable {K I : Type} [Field K] [Algebra K ℂ] [Fintype I] [DecidableEq I]

/-- Independent ratios consume transcendence degree either in the
circuit parameters or in the rank left after subtracting that circuit. -/
private theorem ratio_rank {k m : ℕ} (p : I → ℂ) (b : I) (σ : Fin k → I)
    (hi : AlgebraicIndependent K (fun j => p (σ j)/p b)) (g : Fin m → ℂ)
    (W : Matrix I I ℂ) (hw : EntriesIn (IntermediateField.adjoin K (range g)) W) :
    k ≤ m + (diagonal p-W).rank := by
  let F := IntermediateField.adjoin K (range g)
  let Y := IntermediateField.adjoin F (range p)
  have hp (j : I) : p j∈Y := IntermediateField.subset_adjoin _ _ (mem_range_self j)
  let y (i : Fin k) : Y := ⟨_,Y.div_mem (hp (σ i)) (hp b)⟩
  letI : IsScalarTower K Y ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hI : AlgebraicIndependent K y :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom K Y ℂ) hi
  letI : FaithfulSMul F Y := (faithfulSMul_iff_algebraMap_injective F Y).mpr (algebraMap F Y).injective
  have htr := hI.cardinalMk_le_trdeg
  rw [Cardinal.mk_fin,←trdeg_add_eq K F (A:=Y)] at htr
  have hf : Algebra.trdeg K F≤(m:Cardinal) := by
    simpa only [Cardinal.mk_fin] using trdeg_intermediateFieldAdjoin_range_le (F:=K) g
  let W' : Matrix I I F := fun i j => ⟨W i j,hw i j⟩
  have hR : Algebra.trdeg F Y≤((diagonal p-W).rank:Cardinal) := field_rank p W'
  exact_mod_cast htr.trans (add_le_add hf hR)

/-- On a simple Hermitian spectrum with projector entries in K,
every scalar multiple of a circuit leaves rank at least the number
of independent relative phases minus sixteen per gate and one scalar. -/
theorem circuit_residual_rank {F : Type} [Field F] [Algebra F ℂ] (K : IntermediateField F ℂ)
    {N k : ℕ} (H : selfAdjoint (Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) (hh : EntriesIn K H.val)
    (he : ∀ j, (H.2.isHermitian.eigenvalues j:ℂ)∈K) (hinj : Function.Injective H.2.isHermitian.eigenvalues)
    (t : ℝ) (b : Fin N → Bool) (σ : Fin k → (Fin N → Bool))
    (hi : AlgebraicIndependent K (fun j => anchorPhase H.2.isHermitian.eigenvalues (σ j) t /
      anchorPhase H.2.isHermitian.eigenvalues b t)) (C : TwoQubitCircuit N) (z : ℂ) :
    k≤C.gateCount*16+1+(unitaryEvolution H.val t-z • C.eval.val).rank := by
  obtain ⟨B,hB,hdet,hdiag⟩ := projector_frame K H.2.isHermitian hh he hinj
  obtain ⟨g,hg⟩ := C.exists_sixteenGenerators_eval_entries (K:=K)
  let v : Fin (C.gateCount*16+1) → ℂ := Fin.cons (α:=fun _ => ℂ) z g
  let E := IntermediateField.adjoin K (range v)
  have hv (i) : v i∈E := IntermediateField.subset_adjoin _ _ (mem_range_self i)
  have hz : z∈E := hv 0
  have hsub : Algebra.adjoin K (range g)≤E.toSubalgebra :=
    Algebra.adjoin_le (fun x hx => by obtain ⟨j,rfl⟩ := hx; exact hv j.succ)
  have incl (a : ℂ) (ha : a∈K) : a∈E := E.algebraMap_mem (⟨a,ha⟩:K)
  have hB' : EntriesIn E B := fun i j => incl _ (hB i j)
  have hc : EntriesIn E C.eval.val := fun i j => hsub (hg i j)
  let W := B⁻¹*(z • C.eval.val)*B
  have hW : EntriesIn E W := (hB'.inv.mul (EntriesIn.smul hz hc)).mul hB'
  let p (i : Fin N → Bool) := anchorPhase H.2.isHermitian.eigenvalues i t
  let X := unitaryEvolution H.val t-z • C.eval.val
  have heq : B⁻¹*X*B=diagonal p-W := by
    dsimp only [X]
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,hdiag,Matrix.nonsing_inv_mul_cancel_left _ _ hdet]
  have hr := ratio_rank p b σ hi v W hW
  rw [←heq] at hr
  exact hr.trans (Nat.add_le_add_left ((rank_mul_le_left ..).trans (rank_mul_le_right ..)) _)

#print axioms circuit_residual_rank
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.RelativeMultiplicity
