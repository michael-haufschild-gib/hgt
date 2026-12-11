import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.GaussianChart
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.ToleranceResponse.AffineBranch
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ClockSpectrum.ResonantReturns.FirstScalarEntry

/-! # The exact physical error branch through a prescribed scalar first return -/

open Set Filter MeasureTheory Real Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.DetunedWindows
open SharpOccupation ResonantReturns
noncomputable section
open private arc_inverse from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ClockSpectrum.ResonantReturns.FirstScalarEntry

/-- A physical scalar entry attains exactly its defining error. The preceding
absence bounds its left limit from below and continuity fixes the endpoint. -/
private theorem at_arc_entry {K : ℕ} (H : selfAdjoint (Register K)) {q t : ℝ}
    (hq : q∈Ioo (0:ℝ) (1/2))
    (he : visitEntry (fun j => -H.2.isHermitian.eigenvalues j/(2*π)) q t) :
    orbitCircuitDistance H 0 t=zeroGateArcTolerance q := by
  obtain ⟨htol,hq'⟩ := arc_inverse hq
  have hiff (s : ℝ) : flow (fun j => -H.2.isHermitian.eigenvalues j/(2*π)) s ∈ enclosingUnitArc q ↔
      orbitCircuitDistance H 0 s ≤ zeroGateArcTolerance q := by
    have hh := physical_visit H htol.1 htol.2 s
    rw [hq'] at hh
    exact hh.trans (hasProjectiveCircuitApproximation_iff_infDist ..)
  refine le_antisymm ((hiff _).1 he.1) ?_
  obtain ⟨B,hB,hpre⟩ := he.2
  have hp : ∀ᶠ s in 𝓝[<] t, zeroGateArcTolerance q ≤ orbitCircuitDistance H 0 s := by
    filter_upwards [self_mem_nhdsWithin,Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (lt_mem_nhds (sub_lt_self t hB))] with s hs hlow
    exact (lt_of_not_ge fun hh => hpre s ⟨hlow,hs⟩ ((hiff _).2 hh)).le
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    ((orbitCircuitDistance_lipschitz H 0).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hp

/-- At any prescribed tolerance the first scalar return from every positive
outside origin lies on a smooth physical branch. Its enclosing width is
affine in time with strictly negative slope given by the closing gap. -/
theorem gaussian_first_scalar_error_branch (e : ℝ) (he : 0<e) (hsmall : e<sqrt 2) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let K := k+3
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let w (j : Fin K → Bool) := -H.2.isHermitian.eigenvalues j/(2*π)
      ∀ a > (0:ℝ), e<orbitCircuitDistance H 0 a →
        let v := PrecisionReturns.firstVisit H a 0 e
        ∃ i j, w j < w i ∧ ∀ᶠ b : ℝ in 𝓝 0,
          orbitCircuitDistance H 0 (v+b)=zeroGateArcTolerance (physicalArc e-b*(w i-w j)) := by
  filter_upwards [EntrySensitivity.gaussian_first_empty_inward_face e he hsmall] with ω hω
  intro k K H w a ha hout v
  obtain ⟨i,j,hface⟩ := hω k a ha hout
  let r := physicalArc e
  let g := w i-w j
  have hg : 0<g := sub_pos.mpr hface.1
  have hr := (physicalArc_spec he hsmall).1
  have hq : Tendsto (fun b : ℝ => r-b*g) (𝓝 0) (𝓝 r) := by
    have hc : Continuous (fun b : ℝ => r-b*g) := continuous_const.sub (continuous_id.mul_const g)
    simpa only [zero_mul,sub_zero] using (hc.continuousAt (x:=0)).tendsto
  have hb := strict_entry_width_branch w hr.1 hr.2 hface
  refine ⟨i,j,hface.1,?_⟩
  filter_upwards [hq.eventually hb,hq.eventually (Ioo_mem_nhds hr.1 hr.2)] with b hb hinside
  have hdate : v+(r-(r-b*g))/g=v+b := by field_simp [hg.ne']; ring
  have hentry := hb.2.1
  change visitEntry w (r-b*g) (v+(r-(r-b*g))/g) at hentry
  rw [hdate] at hentry
  exact at_arc_entry H hinside hentry

/-- The physical first scalar date has strictly affordable dates arbitrarily
soon on its right; an isolated threshold contact is impossible. -/
theorem gaussian_first_scalar_strict_interior (e : ℝ) (he : 0<e) (hsmall : e<sqrt 2) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let K := k+3
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      ∀ a > (0:ℝ), e<orbitCircuitDistance H 0 a →
        let v := PrecisionReturns.firstVisit H a 0 e
        ∀ᶠ b : ℝ in 𝓝[>] 0, orbitCircuitDistance H 0 (v+b)<e := by
  filter_upwards [gaussian_first_scalar_error_branch e he hsmall] with ω hω
  intro k K H a ha hout v
  obtain ⟨i,j,hij,hbranch⟩ := hω k a ha hout
  let w (l : Fin K → Bool) := -H.2.isHermitian.eigenvalues l/(2*π)
  let g := w i-w j
  have hg : 0<g := sub_pos.mpr hij
  have hr := physicalArc_spec he hsmall
  have hnear : 0 < physicalArc e/g := div_pos hr.1.1 hg
  filter_upwards [hbranch.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds hnear)] with b hbranch hb hlimit
  change 0<b at hb
  have hbg : b*g<physicalArc e := (lt_div_iff₀ hg).mp hlimit
  change orbitCircuitDistance H 0 (v+b)=zeroGateArcTolerance (physicalArc e-b*g) at hbranch
  rw [hbranch]
  apply LT.lt.trans_eq _ hr.2
  apply strictMonoOn_zeroGateArcTolerance
  · exact ⟨(sub_pos.mpr hbg).le,(sub_le_self _ (mul_pos hb hg).le).trans hr.1.2.le⟩
  · exact ⟨hr.1.1.le,hr.1.2.le⟩
  · exact sub_lt_self _ (mul_pos hb hg)

#print axioms gaussian_first_scalar_error_branch
#print axioms gaussian_first_scalar_strict_interior
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.DetunedWindows
