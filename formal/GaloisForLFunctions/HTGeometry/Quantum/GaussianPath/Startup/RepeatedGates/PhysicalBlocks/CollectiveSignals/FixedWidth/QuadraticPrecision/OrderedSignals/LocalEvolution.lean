import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.Coherent.PhysicalReading

/-! # A supported unitary replacement for each physical probe -/

open Matrix Set Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
open private perturb from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.CorrectedReporter
noncomputable section
private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
variable {n : ℕ}

private def incidentShell (T : Finset (Fin (n+2))) (u : PathShell n) : PathShell n :=
  u-pathShellOnSites Tᶜ u

private theorem incidentShell_apply (T : Finset (Fin (n+2))) (u : PathShell n) (l) :
    incidentShell T u l=if PathWordSupportedIn Tᶜ l then 0 else u l := by
  classical
  change u l-(if PathWordSupportedIn Tᶜ l then u l else 0)=_
  split <;> simp_all

private theorem same_perturbation (e f : Fin (n+1)) (u : PathShell n) :
    packetPerturbation e f (incidentShell (tripleSites e f) u)=packetPerturbation e f u := by
  let T := tripleSites e f
  have hz : pathShellOnSites Tᶜ (incidentShell T u)=0 := by
    ext l
    change (if PathWordSupportedIn Tᶜ l then incidentShell T u l else 0)=0
    simp only [incidentShell_apply]
    split <;> simp_all
  unfold packetPerturbation
  change incidentShell T u-(pathShellOnSites Tᶜ (incidentShell T u)+_)=_
  rw [hz,zero_add]
  dsimp only [incidentShell,T]
  abel

/-- Removing all terms disjoint from the triple preserves its
first-order perturbation and decreases the incident coefficient mass.
The true evolved probe is within t²/128 of a supported Hermitian unitary. -/
theorem guarded_local_evolution {e f : Fin (n+1)} (hm : e.succ=f.castSucc) {i : Fin (n+2)}
    (hi : i∈tripleSites e f) (u : PathShell n) {t : ℝ} (ht : 0≤t) :
    let T := tripleSites e f
    let S := incidentSites T
    let d := ‖pathHamiltonian (packetPerturbation e f u)‖
    let E := ∑ l∈S.biUnion pathIncidentLabels, |u l|
    let U := unitaryEvolution (pathHamiltonian u) t
    let P := packetProbe e i
    4*d*(2*E+d)≤1/256 →
      ∃ W : unitary (Reg (n+2)), IsSiteSupported S W.val ∧
        ‖star U*P*U-star W.val*P*W.val‖≤t^2/128 := by
  intro T S d E U P hcal
  let v := incidentShell T u
  let H := pathHamiltonian v
  let W : unitary (Reg (n+2)) := ⟨unitaryEvolution H t,unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian v) t⟩
  have hH : H=pathHamiltonian u-pathHamiltonianOnSites Tᶜ u := by
    change pathHamiltonianLM n (u-pathShellOnSites Tᶜ u)=_
    rw [map_sub,pathHamiltonianOnSites_eq_pathHamiltonian_pathShellOnSites]
    rfl
  refine ⟨W,isSiteSupported_unitaryEvolution (hH ▸ incident_difference_supported u T) t,?_⟩
  let B := packetImage e f i
  have hB := packetImage_unitary hm i
  have herr (w : PathShell n) (hw : packetPerturbation e f w=packetPerturbation e f u)
      (hE : ∑ l∈S.biUnion pathIncidentLabels, |w l|≤E) :
      let Z := unitaryEvolution (pathHamiltonian w) t
      ‖star Z*P*Z*B-correctedReporter e f i u t‖≤t^2/256 := by
    intro Z
    have h := correctedReporter_error hm hi w t ht
    have hk : correctedReporter e f i w t=correctedReporter e f i u t := by simp only [correctedReporter,perturb,hw]
    dsimp only [perturb] at h
    rw [hk,hw] at h
    simp only [norm_smul,norm_neg,Complex.norm_I,one_mul] at h
    have hc : 4*d*(2*(∑ l∈S.biUnion pathIncidentLabels, |w l|)+d)≤1/256 :=
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hE zero_le_two) le_rfl) (by dsimp only [d]; positivity)).trans hcal
    exact h.trans ((mul_le_mul_of_nonneg_left hc (sq_nonneg t)).trans_eq (by ring))
  have hv : (∑ l∈S.biUnion pathIncidentLabels, |v l|)≤E := by
    refine sum_le_sum (fun l _ => ?_)
    rw [show v l=_ from incidentShell_apply T u l]
    split <;> simp
  have hl := herr u rfl le_rfl
  have hr := herr v (same_perturbation e f u) hv
  have h := norm_sub_le_norm_sub_add_norm_sub (star U*P*U*B) (correctedReporter e f i u t) (star W.val*P*W.val*B)
  rw [←sub_mul,CStarRing.norm_mul_mem_unitary _ hB,norm_sub_rev (correctedReporter e f i u t)] at h
  change ‖star W.val*P*W.val*B-correctedReporter e f i u t‖≤_ at hr
  linarith only [h,hl,hr]

#print axioms guarded_local_evolution
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
