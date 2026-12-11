import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.DetunedWindows.FirstReading.Clock
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.DetunedWindows.FirstReading.ScalarBranch
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.CrossingWidth

/-! # Reading the first scalar return's closing gap and winding from two tolerances -/

open Set Filter MeasureTheory Real Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.PrecisionResponse
open SharpOccupation EmptyVisitFlux PrecisionReturns ResonantReturns
open EmptyVisitFlux.Subdivisions.DetunedWindows (first_visit_right_clearance)
open private arc_inverse from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ClockSpectrum.ResonantReturns.FirstScalarEntry
noncomputable section

private theorem contact_integer {I : Type*} (w : I → ℝ) {i j : I} {r t : ℝ}
    (hr : 0≤r) (ht : 0<t) (hf : inwardFace w r t i j) :
    ∃ m : ℤ, 0 < m ∧ t*(w i-w j)+r=(m:ℝ) := by
  have hn : ((-(t*(w i-w j)):ℝ):UnitAddCircle)=(r:UnitAddCircle) := by
    rw [←hf.2.1]
    simp only [flow,←AddCircle.coe_sub]
    congr 1
    ring
  have hz : ((t*(w i-w j)+r:ℝ):UnitAddCircle)=0 := by
    rw [AddCircle.coe_add,←hn,AddCircle.coe_neg,add_neg_cancel]
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff 1).mp hz
  rw [zsmul_eq_mul,mul_one] at hm
  have hmpos : (0:ℝ) < m := by rw [hm]; exact add_pos_of_pos_of_nonneg (mul_pos ht (sub_pos.mpr hf.1)) hr
  exact ⟨m,by exact_mod_cast hmpos,hm.symm⟩

/-- Pair separation protects the local affine date from a competing earlier
visit; compact clearance controls everything preceding that pair's gap. -/
private theorem first_at_nearby_width {K : ℕ} (H : selfAdjoint (PrecisionReturns.Register K)) (a : ℝ)
    {e : ℝ} (he : 0<e) (hs : e<sqrt 2) (hout : e<orbitCircuitDistance H 0 a)
    {i j : Fin K → Bool} :
    let r := physicalArc e
    let w (l : Fin K → Bool) := -H.2.isHermitian.eigenvalues l/(2*π)
    let v := firstVisit H a 0 e
    let g := w i-w j
    inwardFace w r v i j → ∀ᶠ q : ℝ in 𝓝 r,
      firstVisit H a 0 (zeroGateArcTolerance q)=v+(r-q)/g := by
  intro r w v g hf
  have hg : 0<g := sub_pos.mpr hf.1
  have hr := (physicalArc_spec he hs).1
  have hr₀ : zeroGateArcTolerance r=e := (physicalArc_spec he hs).2
  have hav : a<v := (FirstGate.first_empty_entry_of_outside H he hs hout).1
  let u (q : ℝ) := v+(r-q)/g
  let h := ((1-2*r)/g)/2
  have hh : 0<h := half_pos (div_pos (by linarith only [hr.2]) hg)
  have hu : u r=v := by simp [u]
  obtain ⟨κ,hκ,hlo⟩ := first_visit_right_clearance H a 0 he hh
  have hl := hlo (e+κ) ⟨le_add_of_nonneg_right hκ.le,le_rfl⟩
  have hc : Continuous u := by dsimp [u]; fun_prop
  have hT : Continuous zeroGateArcTolerance := by unfold zeroGateArcTolerance; fun_prop
  have hgap : Continuous (fun q => u q-(1-2*q)/g) := by fun_prop
  have hgro : u r-(1-2*r)/g < v-h := by rw [hu]; dsimp only [h] at hh ⊢; linarith only [hh]
  have hfa := strict_entry_width_branch w hr.1 hr.2 hf
  filter_upwards [hfa,Ioo_mem_nhds hr.1 hr.2,
    hc.continuousAt.tendsto.eventually_const_lt (show a<u r by rw [hu]; exact hav),
    hT.continuousAt.tendsto.eventually_lt_const (show zeroGateArcTolerance r<e+κ by rw [hr₀]; linarith only [hκ]),
    hgap.continuousAt.tendsto.eventually_lt_const hgro] with q hface hq hau htol hexclude
  obtain ⟨hq',harc⟩ := arc_inverse hq
  let f := firstVisit H a 0 (zeroGateArcTolerance q)
  have hfirst := firstVisit_isLeast H a 0 hq'.1
  have hphysical := fun t => physical_visit H hq'.1 hq'.2 t
  simp only [harc] at hphysical
  have hfu : f≤u q := hfirst.2 ⟨hau.le,(hphysical _).mp hface.2.1.1⟩
  have hcf : orbitCircuitDistance H 0 f ≤ zeroGateArcTolerance q :=
    (hasProjectiveCircuitApproximation_iff_infDist ..).mp hfirst.1.2
  have hlate : firstVisit H a 0 (e+κ)≤f := (firstVisit_isLeast H a 0 (add_pos he hκ)).2
    ⟨hfirst.1.1,(hasProjectiveCircuitApproximation_iff_infDist ..).mpr (hcf.trans htol.le)⟩
  apply hfu.antisymm
  by_contra! hearlier
  have hsep := gap_before_contact w hq.1.le hearlier ((hphysical _).mpr hfirst.1.2) hf.1 hface.1.2.1
  change 1-2*q ≤ (u q-f)*g at hsep
  have hd := (div_le_iff₀ hg).mpr hsep
  change v-h < _ at hl
  linarith only [hexclude,hd,hl,hlate]

/-- The actual return at the original crossing and all sufficiently close
arc widths share one closing pair and one positive integer winding. Their
time difference divided into the width difference recovers the gap exactly. -/
theorem gaussian_original_scalar_precision_readings :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (PrecisionReturns.Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget K
      let w (l : Fin K → Bool) := -H.2.isHermitian.eigenvalues l/(2*π)
      let r := physicalArc (1/10)
      ∃ σ > (0:ℝ), orbitCircuitDistance H P σ=9/80 ∧
        (∀ t ∈ Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        let v := firstVisit H σ 0 (1/10)
        ∃ i j, ∃ m : ℤ, w j<w i ∧ 0 < m ∧
          v*(w i-w j)+r=(m:ℝ) ∧ ∀ᶠ q : ℝ in 𝓝 r,
            let u := firstVisit H σ 0 (zeroGateArcTolerance q)
            u*(w i-w j)+q=(m:ℝ) ∧ (q≠r → (q-r)/(v-u)=w i-w j) := by
  have he : (1/10:ℝ)<sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  filter_upwards [LocalPatches.gaussian_first_crossing_local_width,
    EntrySensitivity.gaussian_first_empty_inward_face (1/10) (by norm_num) he] with ω hc hf
  filter_upwards [hc] with k hcross
  intro K H P w r
  obtain ⟨σ,hσ,hlevel,hpre,_⟩ := hcross
  have hpos : 0<σ := (by dsimp only [LocalPatches.localCrossingWidth]; positivity :
    (0:ℝ)≤LocalPatches.localCrossingWidth K).trans_lt hσ
  have hout : 1/10<orbitCircuitDistance H 0 σ := by
    by_contra! hlo
    obtain ⟨z,hz,C,hC,hfit⟩ := (hasProjectiveCircuitApproximation_iff_infDist ..).mpr hlo
    have hbudget : HasProjectiveCircuitApproximation K (1/10) P (unitaryEvolution H.val σ) :=
      ⟨z,hz,C,hC.trans (Nat.zero_le _),hfit⟩
    have hc : orbitCircuitDistance H P σ≤1/10 := (hasProjectiveCircuitApproximation_iff_infDist ..).mp hbudget
    linarith only [hc,hlevel]
  refine ⟨σ,hpos,hlevel,hpre,?_⟩
  intro v
  obtain ⟨i,j,hface⟩ := hf k σ hpos hout
  have hv := (firstVisit_isLeast H σ 0 (by norm_num : (0:ℝ)<1/10)).1.1
  obtain ⟨m,hm,hw⟩ := contact_integer w (physicalArc_spec (by norm_num) he).1.1.le (hpos.trans_le hv) hface
  let g := w i-w j
  have hg : 0<g := sub_pos.mpr hface.1
  refine ⟨i,j,m,hface.1,hm,hw,?_⟩
  filter_upwards [first_at_nearby_width H σ (by norm_num) he hout hface] with q hq
  intro u
  change u=v+(r-q)/g at hq
  have heq : (u-v)*g=r-q := by rw [hq,add_sub_cancel_left,div_mul_cancel₀ _ hg.ne']
  change v*g+r=(m:ℝ) at hw
  change u*g+q=(m:ℝ) ∧ (q≠r → (q-r)/(v-u)=g)
  refine ⟨by linarith only [heq,hw],fun hne => ?_⟩
  have huv : v-u≠0 := by intro h; rw [sub_eq_zero.mp h,sub_self,zero_mul] at heq; exact hne (sub_eq_zero.mp heq.symm).symm
  apply (div_eq_iff huv).mpr
  linarith only [heq]

#print axioms gaussian_original_scalar_precision_readings
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.PrecisionResponse
