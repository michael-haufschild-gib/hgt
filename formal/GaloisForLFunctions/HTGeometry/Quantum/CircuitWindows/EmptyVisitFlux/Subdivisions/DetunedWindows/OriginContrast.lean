import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.IrrationalDates.GateLaw
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.TrajectoryProfiles.ScalarDistance
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.CrossingWidth

/-! # Failure of uniform fractional-entry occupation near unit dilation -/

open Filter MeasureTheory Set Topology
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.DetunedWindows
open SharpOccupation
open LocalPatches (localCrossingWidth gaussian_first_crossing_local_width gaussian_local_travel_at_error)
open private empty_at_zero from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.TrajectoryProfiles.ScalarDistance
noncomputable section

/-- Fraction of the entry record whose dilated readings fit s gates. -/
def readingFraction {K : ℕ} (H : selfAdjoint (Register K)) (s : ℕ)
    (o α : ℝ) (F : Finset ℝ) : ℝ :=
  ((F.filter fun t => o+α*t ∈ visitSet H s (1/10)).card:ℝ)/F.card

/-- For every fixed nonexceptional dilation, the two offsets have identical
limiting occupation. On the same records a detuning at most c/T gives
fractions exactly one at identity and zero at the original plateau crossing. -/
theorem gaussian_entry_dilation_origin_contrast :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∃ B : Set ℝ, B.Countable ∧ ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget K
      let F := entryDates (fun l => -H.2.isHermitian.eigenvalues l) (physicalArc (1/800))
      ∃ σ > (0:ℝ), orbitCircuitDistance H P σ=9/80 ∧
        (∀ t ∈ Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        (∀ s : ℕ, ∀ α∉B, Tendsto (fun T : ℝ =>
          readingFraction H s 0 α (F T)-readingFraction H s σ α (F T)) atTop (𝓝 0)) ∧
        ∃ c > (0:ℝ), ∀ᶠ T : ℝ in atTop, ∀ δ ∈ Icc (0:ℝ) (c/T), ∀ s ≤ P/2,
          readingFraction H s 0 (1+δ) (F T)=1 ∧ readingFraction H s σ (1+δ) (F T)=0 := by
  filter_upwards [IrrationalDates.gaussian_fractional_entry_complexity,gaussian_empty_visit_flux,
    gaussian_first_crossing_local_width,gaussian_local_travel_at_error] with ω hα hf hc hl
  obtain ⟨B,hB,hα⟩ := hα
  refine ⟨B,hB,?_⟩
  filter_upwards [hc,hl] with k hc htravel
  intro K H P F
  obtain ⟨σ,hσ,hlevel,hpre,_⟩ := hc
  let W := circuitHamiltonianSpectralWidth H/2
  let w := localCrossingWidth K
  have hW : 0≤W := div_nonneg (circuitHamiltonianSpectralWidth_nonneg H) zero_le_two
  have hw : 0<w := by dsimp only [w,localCrossingWidth]; positivity
  have hη : (1/800:ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨σ,hw.trans hσ,hlevel,hpre,?_,?_⟩
  · intro s α ha
    obtain ⟨p,_,hp⟩ := hα k s (1/10)
    have h := hp α ha (1/800) ⟨by norm_num,hη⟩
    simpa only [readingFraction,sub_self] using (h 0).sub (h σ)
  let c := min w ((1/20)/(1+W))
  have hden : 0<1+W := by linarith only [hW]
  refine ⟨c,lt_min hw (div_pos (by norm_num) hden),?_⟩
  obtain ⟨hF,hpos,hrate,_⟩ := hf k (1/800) (by norm_num) hη
  filter_upwards [hrate.eventually_const_lt hpos,eventually_gt_atTop (0:ℝ)] with T hcount hT
  have hcard : (F T).card ≠ 0 := by
    intro hz
    change 0<((F T).card:ℝ)/T at hcount
    simp only [hz,Nat.cast_zero,zero_div,lt_self_iff_false] at hcount
  intro δ hδ s hs
  have hδT := (le_div_iff₀ hT).mp hδ.2
  have bounds {t : ℝ} (ht : t∈F T) :
      (1+δ)*t ∈ visitSet H s (1/10) ∧ σ+(1+δ)*t ∉ visitSet H s (1/10) := by
    obtain ⟨ht₀,htT,hvis,_⟩ := (hF t T).mp ht
    have hp : 0≤δ*t := mul_nonneg hδ.1 ht₀.le
    have hdt := (mul_le_mul_of_nonneg_left htT hδ.1).trans hδT
    have hc := (le_div_iff₀ hden).mp (hdt.trans (min_le_right ..))
    have hsmall : W*(δ*t) ≤ 1/20 := by linarith only [hc,hp]
    obtain ⟨v,hv,hLip⟩ := orbitCircuitDistance_lipschitz_spectralWidth H 0
    have hlip := hLip.dist_le_mul (δ*t) 0
    rw [Real.dist_eq,Real.dist_eq,empty_at_zero,sub_zero,sub_zero,abs_of_nonneg hp,hv] at hlip
    have hshift := TrajectoryProfiles.scalar_shift_all_distances H hvis 0 (δ*t)
    rw [show δ*t+t=(1+δ)*t by ring] at hshift
    have hcost : orbitCircuitDistance H 0 ((1+δ)*t) ≤ 1/10 := by
      change |orbitCircuitDistance H 0 (δ*t)| ≤ W*(δ*t) at hlip
      linarith only [(abs_le.mp hshift).2,(abs_le.mp hlip).2,hsmall]
    obtain ⟨z,hz,C,hC,hfit⟩ := (hasProjectiveCircuitApproximation_iff_infDist ..).mpr hcost
    refine ⟨⟨z,hz,C,hC.trans (Nat.zero_le _),hfit⟩,?_⟩
    intro hmark
    have hread : orbitCircuitDistance H s (σ+(1+δ)*t) ≤ 1/10 :=
      (hasProjectiveCircuitApproximation_iff_infDist ..).mp hmark
    have he := TrajectoryProfiles.scalar_shift_all_distances H hvis s (σ+δ*t)
    rw [show σ+δ*t+t=σ+(1+δ)*t by ring] at he
    have hnear : orbitCircuitDistance H s (σ+δ*t) ≤ 1/10+1/800 := by
      linarith only [(abs_le.mp he).1,hread]
    have hfar := htravel (1/10+1/800) (by norm_num) σ (σ+δ*t) hlevel.ge s hs
      ((hasProjectiveCircuitApproximation_iff_infDist ..).mpr hnear)
    rw [show σ-(σ+δ*t)= -(δ*t) by ring,abs_neg,abs_of_nonneg hp] at hfar
    exact hfar.not_ge (hdt.trans (min_le_left ..))
  have hid : (F T).filter (fun t => 0+(1+δ)*t ∈ visitSet H s (1/10))=F T :=
    Finset.filter_eq_self.mpr fun t ht => by simpa only [zero_add] using (bounds ht).1
  have hout : (F T).filter (fun t => σ+(1+δ)*t ∈ visitSet H s (1/10))=∅ :=
    Finset.filter_eq_empty_iff.mpr fun t ht => (bounds ht).2
  simp only [readingFraction,hid,hout,Finset.card_empty,Nat.cast_zero,zero_div,
    div_self (Nat.cast_ne_zero.mpr hcard : ((F T).card:ℝ)≠0),and_self]

#print axioms gaussian_entry_dilation_origin_contrast
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.DetunedWindows
