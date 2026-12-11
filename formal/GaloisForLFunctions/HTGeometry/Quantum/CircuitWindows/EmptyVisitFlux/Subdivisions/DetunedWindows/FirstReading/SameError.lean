import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.DetunedWindows.FirstReading.ScalarBranch
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.DetunedWindows.FirstReading.Clock
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.DetunedWindows.PhysicalMesh
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ScalarMidpoint

/-! # Exact-tolerance scalar first waits from nearly resonant readings -/

open Filter MeasureTheory Set Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.DetunedWindows
open SharpOccupation ReturnSpacing.PhysicalComponents
noncomputable section

/-- From a positive outside origin, the first detuned reading affordable at
the very same scalar error recovers the first physical wait. The ordered
small parameters are scalar-entry tolerance and then detuning. -/
theorem gaussian_same_error_scalar_clock (e : ℝ) (he : 0<e) (hs : e<Real.sqrt 2) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      ∀ a > (0:ℝ), e<orbitCircuitDistance H 0 a → ∀ h > (0:ℝ), ∃ c > (0:ℝ),
        ∀ η ∈ Ioo (0:ℝ) c, ∃ b > (0:ℝ), ∀ δ ∈ Ioo (0:ℝ) b,
          let S := markedTimes H a 0 η e δ
          IsLeast S (sInf S) ∧ |δ*sInf S-(PrecisionReturns.firstVisit H a 0 e-a)|<h := by
  obtain ⟨_,hmesh⟩ := gaussian_entry_meshes
  filter_upwards [hmesh,eventual_unit_separation,gaussian_first_scalar_strict_interior e he hs]
    with ω hmesh hsep hinter
  filter_upwards [hmesh,(tendsto_add_atTop_nat 1).eventually hsep] with k hm hsep
  intro K H a ha hout h hh
  let v := PrecisionReturns.firstVisit H a 0 e
  obtain ⟨κ,hκ,hbefore⟩ := first_visit_right_clearance H a 0 he hh
  have hr := hinter k a ha hout
  have hsml : ∀ᶠ z : ℝ in 𝓝[>] 0, 0<z ∧ z<h/2 := by
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds (half_pos hh)).filter_mono nhdsWithin_le_nhds] with z hz hsmall
    exact ⟨hz,hsmall⟩
  obtain ⟨z,hinside,hz⟩ := (hr.and hsml).exists
  let m := orbitCircuitDistance H 0 (v+z)
  change m<e at hinside
  have hm0 : 0 ≤ m := Metric.infDist_nonneg
  refine ⟨min (1/10) (min κ ((e-m)/2)),lt_min (by norm_num) (lt_min hκ (half_pos (sub_pos.mpr hinside))),?_⟩
  intro η hη
  have hη₁ : η∈Ioc (0:ℝ) (1/10) := ⟨hη.1,(hη.2.trans_le (min_le_left ..)).le⟩
  have hη₂ := hη.2.trans_le (min_le_right ..)
  have hηκ := hη₂.trans_le (min_le_left ..)
  have hηm := hη₂.trans_le (min_le_right ..)
  have hinner : m < e-2*η := by linarith only [hηm]
  have hsmall : 0<e-2*η := hm0.trans_lt hinner
  have hfit : v+z∈visitSet H 0 (e-2*η) := (hasProjectiveCircuitApproximation_iff_infDist ..).mpr hinner.le
  have hv := PrecisionReturns.firstVisit_isLeast H a 0 he
  have hlate := (PrecisionReturns.firstVisit_isLeast H a 0 hsmall).2
    (show v+z∈PrecisionReturns.visitSet H a 0 (e-2*η) from ⟨hv.1.1.trans (le_add_of_nonneg_right hz.1.le),hfit⟩)
  obtain ⟨G,hG,hgaps⟩ := hm.1 η hη₁
  let W := circuitHamiltonianSpectralWidth H/2
  have hden : 0<1+W := by dsimp only [W]; linarith only [circuitHamiltonianSpectralWidth_nonneg H]
  refine ⟨min (h/2) (η/(1+W))/G,div_pos (lt_min (half_pos hh) (div_pos hη.1 hden)) hG,?_⟩
  intro δ hδ S
  have hd := (lt_div_iff₀ hG).mp hδ.2
  have hdelay : δ*G<h/2 := hd.trans_le (min_le_left ..)
  have her := (lt_div_iff₀ hden).mp (hd.trans_le (min_le_right ..))
  have hg : W*(δ*G) ≤ η := by linarith only [mul_nonneg hδ.1.le hG.le,her]
  obtain ⟨hmin,hl,hu⟩ := first_marked_bounds H hη.1 hsmall hδ.1 hgaps
    (fun t ht u hu => (hsep η hη₁).2 t ht.1 u hu) hg a 0
  rw [show e-2*η+2*η=e by ring] at hmin hl hu
  have hprior := hbefore (e-2*η+3*η) ⟨by linarith only [hη.1],by linarith only [hηκ]⟩
  change v-h < _ at hprior
  exact ⟨hmin,abs_lt.mpr ⟨by linarith only [hl,hprior],by linarith only [hu,hlate,hdelay,hz.2]⟩⟩

/-- At the original robust crossing, use precisely one tenth for both the
physical scalar return and the affordable mark on the detuned clock. -/
theorem gaussian_original_same_error_scalar_clock :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget K
      ∃ σ > (0:ℝ), orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        ∀ h > (0:ℝ), ∃ c > (0:ℝ), ∀ η ∈ Ioo (0:ℝ) c, ∃ b > (0:ℝ), ∀ δ ∈ Ioo (0:ℝ) b,
          let S := markedTimes H σ 0 η (1/10) δ
          IsLeast S (sInf S) ∧ |δ*sInf S-(PrecisionReturns.firstVisit H σ 0 (1/10)-σ)|<h := by
  filter_upwards [gaussian_same_error_scalar_clock (1/10) (by norm_num) (by nlinarith only [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg 2]),
    ReturnExcursions.OriginalWait.gaussian_original_scalar_midpoint_sign] with ω hf hc
  filter_upwards [hf,hc] with k hf hc
  intro K H P
  obtain ⟨σ,hσ,hlevel,hpre,_⟩ := hc
  refine ⟨σ,hσ,hlevel,hpre,hf _ hσ ?_⟩
  by_contra! h
  obtain ⟨z,hz,C,hC,he⟩ := (hasProjectiveCircuitApproximation_iff_infDist
    (unitaryEvolution H.val σ) 0 (1/10)).mpr h
  have hfit : HasProjectiveCircuitApproximation K (1/10) P (unitaryEvolution H.val σ) :=
    ⟨z,hz,C,hC.trans (Nat.zero_le _),he⟩
  have hd : orbitCircuitDistance H P σ ≤ 1/10 := (hasProjectiveCircuitApproximation_iff_infDist ..).mp hfit
  linarith only [hd,hlevel]

#print axioms gaussian_original_same_error_scalar_clock
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.DetunedWindows
