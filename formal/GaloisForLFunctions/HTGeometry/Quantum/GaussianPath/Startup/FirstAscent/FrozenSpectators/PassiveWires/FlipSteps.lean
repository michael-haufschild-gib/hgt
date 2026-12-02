import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.SpinPackets.MaskedGenerator
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.SheetVectors

/-! # Generator cost of one frozen spin flip -/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.PassiveWires
open SpinPackets Dephasing.GappedSpin.CentralCut
open private projection_contractive from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.ProjectionDefect
open private lift_on_sheet from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.RestrictedEvolution
open private enlarged_eq from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.Compressions
noncomputable section
variable {n K : ℕ}
private abbrev Bits (K : ℕ) := Fin K→Bool

private theorem norm_compressed (S : Finset (Fin K)) (b : Bits K) (H : Matrix (Bits K) (Bits K) ℂ) :
    ‖compressed S b H‖≤‖H‖ := by
  let Φ := Matrix.toEuclideanCLM (n:=Bits K) (𝕜:=ℂ)
  let ψ := Matrix.toEuclideanCLM (n:=S→Bool) (𝕜:=ℂ)
  let P := sheetProjection Sᶜ b
  let B := compressed S b H
  let Z := liftLocalMatrix (A:=fun _ : Fin K => Bool) S B
  change ‖ψ B‖≤‖H‖
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  let x := embed S b v
  have hP : Φ P x=x := projection_embed S b v
  have hp : P*(P*H*P)=P*H*P := by simp only [←mul_assoc,show P*P=P from sheetProjection_sq ..]
  have h : Φ P (Φ H x)=embed S b (ψ B v) := by
    have he := congrArg (fun M => Φ M x) (lift_on_sheet S b H)
    change Φ (P*(P*H*P)) x=Φ (P*Z) x at he
    rw [hp] at he
    have hz : Φ Z x=embed S b (ψ B v) := action_embed S b B v
    have hpe : Φ P (embed S b (ψ B v))=embed S b (ψ B v) := projection_embed S b (ψ B v)
    simpa only [map_mul,mul_apply_eq_comp,hP,hz,hpe] using he
  rw [←norm_embed S b (ψ B v),←h]
  exact (projection_contractive Sᶜ b (Φ H x)).trans (((Φ H).le_opNorm x).trans_eq
    (congrArg (‖H‖*·) (norm_embed S b v)))

private theorem single_shell_norm (u : PathShell n) (i : Fin (n+2)) {M : ℝ}
    (hM : 0≤M) (h : ∀ l∈pathIncidentLabels i, |u l|≤M) :
    ‖pathHamiltonian (incidentShell u {i})‖≤21*M := by
  classical
  let L := pathIncidentLabels i
  let v := incidentShell u {i}
  have hmem (l : PathLabel n) : l∈({i} : Finset _).biUnion pathIncidentLabels ↔ l∈L := by simp [L]
  have hzero (l : PathLabel n) (hl : l∉L) : v l=0 := restricted_zero u (fun hh => hl ((hmem l).mp hh))
  have hbound (l : PathLabel n) (hl : l∈L) : ‖(v l:ℂ) • finitePauliMatrix (pathWord l)‖≤M := by
    rw [norm_smul,norm_finitePauliMatrix (pathWord l),mul_one,Complex.norm_real,Real.norm_eq_abs,
      show v l=u l from restricted_eq u ((hmem l).mpr hl)]
    exact h l hl
  change ‖pathHamiltonian v‖≤_
  rw [pathHamiltonian_eq_sum,←sum_subset (subset_univ L) (fun l _ hl => by
    rw [hzero l hl,Complex.ofReal_zero,zero_smul])]
  apply (norm_sum_le ..).trans ((sum_le_sum hbound).trans _)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast pathIncidentLabels_card i) hM

/-- Changing an exterior bit modifies only its incident terms. This
bound is independent of every coefficient elsewhere on the chain. -/
theorem compressed_single_flip (u : PathShell n) (S : Finset (Fin (n+2))) (i : Fin (n+2))
    (b c : Bits (n+2)) (hi : i∉S) (hb : ∀ j, j≠i → b j=c j)
    {M : ℝ} (hM : 0≤M) (hh : ∀ l∈pathIncidentLabels i, |u l|≤M) :
    ‖compressed S b (pathHamiltonian u)-compressed S c (pathHamiltonian u)‖≤42*M := by
  let A := pathHamiltonian (incidentShell u {i})
  obtain ⟨B,hB,he⟩ := split_frozen u {i}
  have hs : S⊆({i}:Finset _)ᶜ := by intro j hj; simpa using (fun h : j=i => hi (h ▸ hj))
  have hbc : compressed S b B=compressed S c B :=
    enlarged_eq hs hB (fun j hj => hb j (by simpa using hj))
  rw [he]
  change ‖(compressed S b A+compressed S b B)-(compressed S c A+compressed S c B)‖≤_
  rw [hbc,add_sub_add_right_eq_sub]
  have h := single_shell_norm u i hM hh
  exact (norm_sub_le ..).trans (by linarith only [norm_compressed S b A,norm_compressed S c A,h])

#print axioms compressed_single_flip
end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.PassiveWires
