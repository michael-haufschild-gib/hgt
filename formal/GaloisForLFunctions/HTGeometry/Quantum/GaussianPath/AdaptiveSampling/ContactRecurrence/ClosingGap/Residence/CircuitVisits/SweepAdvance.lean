import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.ContactRecurrence.ClosingGap.Residence.FirstWait
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.BudgetComparisons.BondTies
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.FluxOccupation.ArcMargins
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ClockSpectrum.ResonantReturns.FirstScalarEntry

/-! # Affordable bond-sweep intervals from the first scalar residence -/

open Set Filter Finset MeasureTheory Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.AdaptiveSampling.ContactRecurrence.ClosingGap.Residence
open EmptyVisitFlux PrecisionReturns PhaseBoundary.FiniteCertificates.BudgetComparisons
open private arc_inverse from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ClockSpectrum.ResonantReturns.FirstScalarEntry
noncomputable section

/-- An arc containing both ends of a residence shrinks at its midpoint:
each pair of distinct lifts has moved through twice its midpoint clearance. -/
private theorem midpoint_arc {I : Type*} [Fintype I] [Nonempty I] (w : I → ℝ)
    {r g v u : ℝ} (hr : 0≤r) (hs : r<1/2) (hu : 0≤u) (hy : 0≤r-g*u)
    (hgap : ∀ i j, i≠j → g≤|w i-w j|)
    (hstay : ∀ z∈Icc (0:ℝ) (2*u), flow w (v+z)∈enclosingUnitArc r) :
    flow w (v+u)∈enclosingUnitArc (r-g*u) := by
  have h0 := hstay 0 ⟨le_rfl,mul_nonneg (by norm_num) hu⟩
  rw [add_zero] at h0
  obtain ⟨y,b,hy0,hspan⟩ := (arc_iff_lifts _ hr).mp h0
  have hend := end_span w hr hs (mul_nonneg (by norm_num) hu) hstay hy0 hspan
  refine (arc_iff_lifts _ hy).mpr ⟨fun i => y i+u*w i,b,?_,?_⟩
  · intro i
    rw [AddCircle.coe_add,hy0]
    simp only [flow,add_mul,AddCircle.coe_add]
    abel
  · intro i j
    by_cases hij : i=j
    · subst j; simpa only [sub_self] using hy
    have h := mul_le_mul_of_nonneg_right (hgap i j hij) hu
    rcases le_total (w i) (w j) with hle|hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h
      linarith only [hspan i j,h]
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
      linarith only [hend i j,h]

/-- The scalar error gain is linear in the inward time. Dividing the
transport among m sweeps divides its quadratic error by m. -/
private theorem sweep_interval {n : ℕ} (p : PathShell n) {v u g : ℝ} (hu : 0<u) (hg : 0<g)
    (hy : g*u<SharpOccupation.physicalArc (1/10))
    (hgap : let w := fun i => -(generator p).2.isHermitian.eigenvalues i/(2*π)
      ∀ i j, i≠j → g≤|w i-w j|)
    (hstay : ∀ z∈Icc (0:ℝ) (2*u), HasProjectiveCircuitApproximation (n+2) (1/10) 0
      (unitaryEvolution (generator p).val (v+z))) :
    ∀ m : ℕ, 0 < m → ∀ t : ℝ, orbitCircuitDistance (generator p) (m*(n+1)) t ≤
      1/10-g*u+84*‖p‖^2*(t-(v+u))^2/(m:ℝ) := by
  let H := generator p
  let w := fun i => -H.2.isHermitian.eigenvalues i/(2*π)
  let r := SharpOccupation.physicalArc (1/10)
  have he : (0:ℝ)<1/10 := by norm_num
  have hs : (1/10:ℝ)<sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  obtain ⟨hr,hchord⟩ := SharpOccupation.physicalArc_spec he hs
  have hy' : 0<r-g*u := sub_pos.mpr hy
  have hsmall : r-g*u≤r := sub_le_self _ (mul_nonneg hg.le hu.le)
  have hmid := midpoint_arc w hr.1.le hr.2 hu.le hy'.le hgap
    (fun z hz => (physical_visit H he hs _).mpr (hstay z hz))
  obtain ⟨hδ,hinv⟩ := arc_inverse (show r-g*u∈Ioo (0:ℝ) (1/2) from
    ⟨hy',hsmall.trans_lt hr.2⟩)
  have hfit := (physical_visit H hδ.1 hδ.2 (v+u)).mp (hinv.symm ▸ hmid)
  have hmarg := FluxOccupation.chord_margin hy'.le hsmall hr.2.le
  change zeroGateArcTolerance (r-g*u)+(r-(r-g*u))≤zeroGateArcTolerance r at hmarg
  change zeroGateArcTolerance r=1/10 at hchord
  intro m hm t
  let d := t-(v+u)
  let err := d^2/(m:ℝ)*(84*‖p‖^2)
  obtain ⟨z,hz,C,hC,herr⟩ := BondProducts.bond_sweep_error p |d| (abs_nonneg _) m hm
  have hpos : HasProjectiveCircuitApproximation (n+2) err (m*(n+1))
      (unitaryEvolution H.val |d|) := ⟨z,hz,C,hC.le,by simpa only [sq_abs] using herr⟩
  have hstep : HasProjectiveCircuitApproximation (n+2) err (m*(n+1)) (unitaryEvolution H.val d) := by
    rcases le_or_gt 0 d with hd|hd
    · simpa only [abs_of_nonneg hd] using hpos
    · simpa only [abs_of_neg hd,neg_neg] using hpos.neg_time H
  have hfit' := affordable_add_time H hfit hstep
  rw [zero_add,show v+u+d=t by dsimp only [d]; ring] at hfit'
  apply ((hasProjectiveCircuitApproximation_iff_infDist ..).mp hfit').trans
  rw [show err=84*‖p‖^2*(t-(v+u))^2/(m:ℝ) by dsimp only [err,d]; ring]
  linarith only [hmarg,hchord]

/-- A scalar residence yields affordable intervals whose radii grow as
the square root of the number of sweeps. Up to the original crossing
budget these intervals exclude the crossing date, giving a lower bound
on the elapsed scalar wait and a quantitative advance of each first visit. -/
theorem gaussian_scalar_residence_sweep :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let p := pathPauliDisorderShell ω (k+1)
      let H := generator p
      let w := fun i => -H.2.isHermitian.eigenvalues i/(2*π)
      let P := nearHilbertContinuousCircuitBudget K
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        let v := firstVisit H σ 0 (1/10)
        let stay (L : ℝ) := ∀ z∈Icc (0:ℝ) L, HasProjectiveCircuitApproximation K (1/10) 0
          (unitaryEvolution H.val (v+z))
        let sep (g : ℝ) := ∀ i j, i≠j → g≤|w i-w j|
        (∃ L>0, stay L) ∧ (∃ g>0, sep g) ∧ ∀ L>0, stay L → ∀ g>0, sep g →
          ∀ m : ℕ, 0 < m →
          (∀ u>0, 2*u≤L → g*u<SharpOccupation.physicalArc (1/10) →
            (∀ t : ℝ, orbitCircuitDistance H (m*(K-1)) t ≤
              1/10-g*u+84*‖p‖^2*(t-(v+u))^2/(m:ℝ)) ∧
            (m*(K-1)≤P → (m:ℝ)*(1/80+g*u)≤84*‖p‖^2*(v-σ+u)^2)) ∧
          let u := min (v-σ) (min (L/2) (min (SharpOccupation.physicalArc (1/10)/(2*g))
            (((m:ℝ)*g)/(1+336*‖p‖^2))))
          0<u ∧ firstVisit H σ (m*(K-1)) (1/10) ≤ v-u := by
  classical
  have he : (0:ℝ)<1/10 := by norm_num
  have hs : (1/10:ℝ)<sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hr := (SharpOccupation.physicalArc_spec he hs).1.1
  filter_upwards [gaussian_first_wait_residence,gaussian_path_all_prefixes_maximally_projective] with ω hω hsimple
  filter_upwards [hω] with k hk
  intro K p H w P
  obtain ⟨σ,hσ,hcross,hpre,_,_,hstay,_⟩ := hk
  refine ⟨σ,hσ,hcross,hpre,?_⟩
  intro v stay sep
  have hout : 1/10<orbitCircuitDistance H 0 σ := by
    by_contra! h
    obtain ⟨z,hz,C,hC,hfit⟩ := (hasProjectiveCircuitApproximation_iff_infDist ..).mpr h
    have hm : orbitCircuitDistance H P σ≤1/10 := (hasProjectiveCircuitApproximation_iff_infDist ..).mp
      ⟨z,hz,C,hC.trans (Nat.zero_le _),hfit⟩
    linarith only [hcross,hm]
  have hv := (FirstGate.first_empty_entry_of_outside H he hs hout).1
  have hinj : Function.Injective w := fun i j h => (hsimple k).injective
    (neg_inj.mp ((div_left_inj' Real.two_pi_pos.ne').mp h))
  let gap (ij : (Fin K→Bool) × (Fin K→Bool)) := if ij.1=ij.2 then 1 else |w ij.1-w ij.2|
  have hpos (ij) : 0<gap ij := by
    dsimp only [gap]
    split_ifs with h
    · exact zero_lt_one
    · exact abs_pos.mpr (sub_ne_zero.mpr (hinj.ne h))
  let g₀ := univ.inf' univ_nonempty gap
  refine ⟨hstay,⟨g₀,(lt_inf'_iff ..).mpr (fun ij _ => hpos ij),?_⟩,?_⟩
  · intro i j hij
    have h : g₀≤gap (i,j) := inf'_le gap (mem_univ (i,j))
    simpa only [gap,if_neg hij] using h
  intro L hL hstay g hg hsep m hm
  have hm' : 0<(m:ℝ) := Nat.cast_pos.mpr hm
  have hball (u : ℝ) (hu : 0<u) (hL' : 2*u≤L) (hr' : g*u<SharpOccupation.physicalArc (1/10)) :=
    sweep_interval p hu hg hr' hsep (fun z hz => hstay z ⟨hz.1,hz.2.trans hL'⟩) m hm
  constructor
  · intro u hu hLu hr'
    refine ⟨hball u hu hLu hr',?_⟩
    intro hbudget
    have ht := hball u hu hLu hr' σ
    obtain ⟨z,hz,C,hC,hfit⟩ := (hasProjectiveCircuitApproximation_iff_infDist ..).mpr
      ht
    have hh : orbitCircuitDistance H P σ≤1/10-g*u+84*‖p‖^2*(σ-(v+u))^2/(m:ℝ) :=
      (hasProjectiveCircuitApproximation_iff_infDist ..).mp ⟨z,hz,C,hC.trans hbudget,hfit⟩
    rw [show (σ-(v+u))^2=(v-σ+u)^2 by ring] at hh
    rw [mul_comm (m:ℝ)]
    apply (le_div_iff₀ hm').mp
    linarith only [hcross,hh]
  intro u
  have hden : 0<1+336*‖p‖^2 := by positivity
  have hu : 0<u := lt_min (sub_pos.mpr hv) (lt_min (half_pos hL)
    (lt_min (div_pos hr (by positivity)) (div_pos (mul_pos hm' hg) hden)))
  have hσu : u≤v-σ := min_le_left ..
  have hrest := (min_le_right (v-σ) (min (L/2) (min (SharpOccupation.physicalArc (1/10)/(2*g))
    (((m:ℝ)*g)/(1+336*‖p‖^2)))))
  have hLu := hrest.trans (min_le_left ..)
  have hother := hrest.trans (min_le_right ..)
  have hwidth := (le_div_iff₀ (by positivity : 0<2*g)).mp (hother.trans (min_le_left ..))
  have hlim := (le_div_iff₀ hden).mp (hother.trans (min_le_right ..))
  change u*(2*g)≤SharpOccupation.physicalArc (1/10) at hwidth
  change u*(1+336*‖p‖^2)≤(m:ℝ)*g at hlim
  change u≤L/2 at hLu
  have hsmall : g*u<SharpOccupation.physicalArc (1/10) := by linarith only [hwidth,hr]
  have hcost : 84*‖p‖^2*(v-u-(v+u))^2≤(m:ℝ)*(g*u) := by
    nlinarith only [mul_le_mul_of_nonneg_right hlim hu.le,sq_nonneg u]
  have hcheap := hball u hu (by linarith only [hLu]) hsmall (v-u)
  have hpay := (div_le_iff₀ hm').mpr (hcost.trans_eq (mul_comm _ _))
  exact ⟨hu,(firstVisit_isLeast H σ (m*(K-1)) he).2 ⟨by linarith only [hσu],
    (hasProjectiveCircuitApproximation_iff_infDist ..).mpr (hcheap.trans (by linarith only [hpay]))⟩⟩

#print axioms gaussian_scalar_residence_sweep
end
end GaloisForLFunctions.HTGeometry.AdaptiveSampling.ContactRecurrence.ClosingGap.Residence
