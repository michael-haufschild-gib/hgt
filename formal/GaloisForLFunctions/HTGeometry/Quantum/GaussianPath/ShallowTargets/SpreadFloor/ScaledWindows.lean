import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.GaussianThreshold

/-!
# Weak windows turn every date into a short date

The evolution depends on the couplings and the date only through their
product: exp(-itH(u)) = exp(-i(λt)H(u/λ)). A window whose couplings are λ
times those of a window of the short-date theory, up to λ times its
tolerance, acts at the date t as that window does at the date λt:

  if the blocks of S lie in the box scaled by λ, λt ≤ t_R and
  140 (R+1)! ≤ #S · (λt)^(R+1), then no unitary of spread R is within 2/5
  of exp(-itH) up to a phase.
-/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
open NonFolding UntouchedSites RepeatedGates.PhysicalBlocks.CollectiveSignals
noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
variable {n : ℕ}

/-- Multiplying the couplings by c and dividing the date by c leaves the
evolution unchanged. -/
theorem unitaryEvolution_smul_shell (u : PathShell n) (c t : ℝ) :
    unitaryEvolution (pathHamiltonian (c • u)) t=unitaryEvolution (pathHamiltonian u) (c*t) := by
  have h : pathHamiltonian (c • u)=c • pathHamiltonian u := (pathHamiltonianLM n).map_smul c u
  rw [unitaryEvolution,unitaryEvolution,h,smul_comm (-Complex.I) c (pathHamiltonian u),smul_smul,
    mul_comm t c]

theorem disorderShell_scale (ω : PathPauliDisorder) (c : ℝ) (n : ℕ) :
    pathPauliDisorderShell (fun x => c*ω x) n=c • pathPauliDisorderShell ω n := by
  ext l
  rw [pathPauliDisorderShell_apply_source,PiLp.smul_apply,pathPauliDisorderShell_apply_source,
    smul_eq_mul]

/-- **Spread floor from blocks in a scaled box.** -/
theorem spread_floor_of_scaled_boxes (ω : PathPauliDisorder) (R : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (S : Finset ℕ)
    (hS : ∀ k ∈ S, (4*R+9)*(k+1) ≤ n+2 ∧ ∀ j, ω (blockCoord R (k,j)) ∈
      Set.Icc (lam*(boxCentre R j-boxRadius R)) (lam*(boxCentre R j+boxRadius R)))
    {t : ℝ} (ht : 0 < t) (ht₀ : lam*t ≤ spreadTime R)
    (hcard : 2*spreadCount R ≤ (S.card:ℝ)*(lam*t)^(R+1))
    {V : Reg (n+2)} (hV : V ∈ unitary (Reg (n+2))) (hspread : HasSpread R V) {z : ℂ}
    (hz : ‖z‖=1) :
    2/5 < ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ := by
  have hS' : ∀ k ∈ S, (4*R+9)*(k+1) ≤ n+2 ∧ ∀ j, lam⁻¹*ω (blockCoord R (k,j)) ∈
      Set.Icc (boxCentre R j-boxRadius R) (boxCentre R j+boxRadius R) := fun k hk =>
    ⟨(hS k hk).1,fun j => ⟨(le_inv_mul_iff₀ hlam).mpr ((hS k hk).2 j).1,
      (inv_mul_le_iff₀ hlam).mpr ((hS k hk).2 j).2⟩⟩
  have h := spread_floor_of_boxes (n := n) (fun x => lam⁻¹*ω x) R S hS' (mul_pos hlam ht) ht₀
    hcard hV hspread hz
  rwa [disorderShell_scale,unitaryEvolution_smul_shell,←mul_assoc,inv_mul_cancel₀ hlam.ne',
    one_mul] at h

#print axioms spread_floor_of_scaled_boxes
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
