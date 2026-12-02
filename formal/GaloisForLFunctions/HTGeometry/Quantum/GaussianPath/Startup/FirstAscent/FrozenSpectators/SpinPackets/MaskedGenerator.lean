import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.RestrictedEvolution
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.PacketSplit

/-! # Only terms touching a frozen packet contribute to its leakage -/

open Finset Matrix Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.SpinPackets
open Dephasing.GappedSpin.CentralCut
open private restricted_supported from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.PacketSplit
open private matrix_transport lift_on_sheet from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.RestrictedEvolution
noncomputable section
variable {n : ℕ}
private abbrev Bits (K : ℕ) := Fin K→Bool

/-- The portion of the shell incident to at least one frozen site. -/
def incidentShell (u : PathShell n) (F : Finset (Fin (n+2))) :=
  restricted (fun l => l∈F.biUnion pathIncidentLabels) u

theorem split_frozen (u : PathShell n) (F : Finset (Fin (n+2))) :
    ∃ B : Matrix (Bits (n+2)) (Bits (n+2)) ℂ,
      IsSiteSupported Fᶜ B ∧ pathHamiltonian u=pathHamiltonian (incidentShell u F)+B := by
  let L := F.biUnion pathIncidentLabels
  refine ⟨pathHamiltonian (restricted (fun l => l∉L) u),?_,sum_restricted (fun l => l∈L) u⟩
  exact restricted_supported _ _ _ fun l hl => path_supported_compl_of_not_incident F l hl

private theorem preserves_sheet {K : ℕ} (F : Finset (Fin K)) (b : Bits K)
    {B : Matrix (Bits K) (Bits K) ℂ} (hB : IsSiteSupported Fᶜ B) :
    let P := sheetProjection F b
    B*P=P*(P*B*P) := by
  intro P
  have hp : P*(P*B*P)=P*(B*P) := by simp only [←mul_assoc,show P*P=P from sheetProjection_sq ..]
  rw [hp]
  ext x y
  simp only [P,sheetProjection,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hx : x∈sheet F b
  · simp only [if_pos hx,one_mul]
  by_cases hy : y∈sheet F b
  · have h : ¬∀ i∈F, x i=b i := fun hh => hx (mem_filter.mpr ⟨mem_univ _,hh⟩)
    push Not at h
    obtain ⟨i,hi,hne⟩ := h
    have hzero := hB.1 x y ⟨i,by simpa using hi,fun hxy => hne (hxy.trans ((mem_filter.mp hy).2 i hi))⟩
    simp only [hzero,zero_mul,mul_zero]
  · simp only [if_neg hy,mul_zero]

/-- An arbitrary active register contributes no generator defect, even
when it is entangled. The bound uses only the incident coefficients. -/
theorem packet_transport (u : PathShell n) (S : Finset (Fin (n+2))) (b : Bits (n+2)) (t : ℝ) :
    let H := pathHamiltonian u
    let P := sheetProjection Sᶜ b
    ‖unitaryEvolution H t*P-P*liftLocalMatrix S (unitaryEvolution (compressed S b H) t)‖
      ≤ |t| *(sqrt 21*‖incidentShell u Sᶜ‖) := by
  intro H P
  let v := incidentShell u Sᶜ
  let A := pathHamiltonian v
  obtain ⟨J,hJ,hH⟩ := split_frozen u Sᶜ
  have he : J*P=P*(P*J*P) := preserves_sheet Sᶜ b hJ
  let B := liftLocalMatrix (A:=fun _ : Fin (n+2) => Bool) S (compressed S b H)
  have hself : IsSelfAdjoint H := isSelfAdjoint_pathHamiltonian u
  have hselfB := (isHermitian_liftLocalMatrix (A:=fun _ : Fin (n+2) => Bool) S
    (B:=compressed S b H) (hself.isHermitian.submatrix (fill S b))).isSelfAdjoint
  have hd : H*P-P*B=A*P-P*(P*A*P) := by
    rw [←show P*(P*H*P)=P*B from lift_on_sheet S b H,show H=A+J from hH]
    rw [add_mul,mul_add,add_mul,mul_add,he]
    abel
  have hg : ‖H*P-P*B‖≤ sqrt 21*‖v‖ := (congrArg norm hd).le.trans (sheet_generator_defect v Sᶜ b)
  have hb := unitaryEvolution_liftLocalMatrix (A:=fun _ : Fin (n+2) => Bool) S (compressed S b H) t
  exact (congrArg (fun Z => ‖unitaryEvolution H t*P-P*Z‖) hb.symm).le.trans
    ((matrix_transport H B P hself hselfB t).trans (mul_le_mul_of_nonneg_left hg (abs_nonneg t)))

/-- A bound per incident term prices the entire packet by its size. -/
theorem incident_norm_sq (u : PathShell n) (F : Finset (Fin (n+2)))
    (h : ∀ l∈F.biUnion pathIncidentLabels, |u l|≤2) :
    ‖incidentShell u F‖^2 ≤ 84*(F.card:ℝ) := by
  classical
  let L := F.biUnion pathIncidentLabels
  rw [EuclideanSpace.real_norm_sq_eq]
  rw [←sum_subset (subset_univ L) (fun l _ hl => by
    rw [show incidentShell u F l=0 from restricted_zero u hl,zero_pow (by decide : 2≠0)])]
  have hh (l) (hl : l∈L) : (incidentShell u F l)^2≤4 := by
    rw [show incidentShell u F l=u l from restricted_eq u hl,←sq_abs (u l)]
    exact (pow_le_pow_left₀ (abs_nonneg _) (h l hl) 2).trans_eq (by norm_num)
  apply (sum_le_sum hh).trans
  rw [sum_const,nsmul_eq_mul]
  have hc : (L.card:ℝ)≤21*F.card := by exact_mod_cast pathIncident_union_card F
  exact (mul_le_mul_of_nonneg_right hc (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)

#print axioms packet_transport
end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.SpinPackets
