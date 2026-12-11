import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.DetunedWindows.PhysicalMesh
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ScalarMidpoint

/-! # Original first waits from positive clearance of detuned true entries -/

open Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.DetunedWindows
open SharpOccupation ReturnSpacing.PhysicalComponents
noncomputable section

/-- A positive lower margin uniform over fine scalar tolerances and all
sufficiently long observation horizons for each such tolerance. -/
def detunedClearance {K : ℕ} (H : selfAdjoint (Register K)) (s : ℕ) (a L : ℝ) : Prop :=
  ∃ δ > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) (min (1/10) (δ/4)), ∀ᶠ T : ℝ in atTop,
    1/10+δ ≤ sampleMinimum H s η a L T

private theorem eventual_control {K : ℕ} (H : selfAdjoint (Register K)) (M G δ : ℝ)
    (hG : 0<G) (hδ : 0<δ) : ∀ᶠ T : ℝ in atTop,
    G≤T ∧ ∀ L≤M, meshError H L G T ≤ δ := by
  let c := circuitHamiltonianSpectralWidth H/2*G
  have hc : 0≤c := mul_nonneg (div_nonneg (circuitHamiltonianSpectralWidth_nonneg H) zero_le_two) hG.le
  filter_upwards [eventually_ge_atTop G,eventually_ge_atTop (c*M/δ)] with T hT hm
  refine ⟨hT,fun L hL => ?_⟩
  rw [show meshError H L G T=c*L/T by dsimp only [meshError,c]; ring,
    div_le_iff₀ (hG.trans_le hT),mul_comm δ]
  exact (mul_le_mul_of_nonneg_left hL hc).trans ((div_le_iff₀ hδ).mp hm)

private theorem uniform_approximation {K : ℕ} (H : selfAdjoint (Register K))
    (hentries : ∀ η ∈ Ioc (0:ℝ) (1/10), ∃ G > (0:ℝ), ∀ b : ℝ,
      ∃ t ∈ Icc b (b+G), Entry (visitSet H 0 η) t)
    (M δ : ℝ) (hδ : 0<δ) (η : ℝ) (hη : η∈Ioc (0:ℝ) (min (1/10) (δ/2))) :
    ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, ∀ L ∈ Icc (0:ℝ) M, ∀ s : ℕ,
      |sampleMinimum H s η a L T-windowMinimum H s a L| ≤ δ := by
  obtain ⟨G,hG,hrec⟩ := hentries η ⟨hη.1,hη.2.trans (min_le_left ..)⟩
  filter_upwards [eventual_control H M G (δ/2) hG (half_pos hδ)] with T hc
  intro a L hL s
  have hh := minimum_bounds H hG hrec hc.1 a L hL.1 s
  have hsmall := hη.2.trans (min_le_right ..)
  exact abs_le.mpr ⟨by linarith only [hh.1,hsmall,hδ],by linarith only [hh.2,hsmall,hc.2 L hL.2]⟩

/-- A compact physical interval is free of affordable visits exactly when
its minimum has positive clearance at the stated error. -/
private theorem wait_iff_minimum {K : ℕ} (H : selfAdjoint (Register K)) (a L : ℝ)
    (hL : 0≤L) (s : ℕ) :
    a+L < PrecisionReturns.firstVisit H a s (1/10) ↔ 1/10 < windowMinimum H s a L := by
  let t := AccuracyScales.IntervalMinima.bestDate H s a L
  have hm := AccuracyScales.IntervalMinima.bestDate_spec H s a L
  rw [max_eq_left hL] at hm
  have hf := PrecisionReturns.firstVisit_isLeast H a s (by norm_num : (0:ℝ)<1/10)
  constructor
  · intro hw
    by_contra! h
    have hfit : t∈visitSet H s (1/10) := (hasProjectiveCircuitApproximation_iff_infDist ..).mpr h
    exact hw.not_ge ((hf.2 ⟨hm.1.1,hfit⟩).trans hm.1.2)
  · intro h
    by_contra! hw
    have hh := hm.2 _ ⟨hf.1.1,hw⟩
    have he := (hasProjectiveCircuitApproximation_iff_infDist ..).mp hf.1.2
    exact h.not_ge (hh.trans he)

/-- The sample minimum is attained at a genuine entry on each sufficiently
long observation interval. Only finitely many true entries occur there. -/
theorem gaussian_sample_minimum_attained :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      ∀ η ∈ Ioc (0:ℝ) (1/10), ∃ G > (0:ℝ), ∀ T ≥ G,
        (samples H η T).Finite ∧ ∀ (a L : ℝ) (s : ℕ), ∃ t ∈ samples H η T,
          orbitCircuitDistance H s (detuned a L T t)=sampleMinimum H s η a L T := by
  obtain ⟨_,h⟩ := gaussian_entry_meshes
  filter_upwards [h,gaussian_empty_visit_flux] with ω hw hf
  filter_upwards [hw] with k hk
  intro K H η hη
  obtain ⟨G,hG,hgap⟩ := hk.1 η hη
  refine ⟨G,hG,?_⟩
  intro T hT
  let E := fun j => -H.2.isHermitian.eigenvalues j
  let F := entryDates E (physicalArc η) T
  have hflux := (hf k η hη.1 (hη.2.trans_lt (by nlinarith only [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg 2] : (1/10:ℝ) < Real.sqrt 2))).1
  have hfin : (samples H η T).Finite := (F.finite_toSet.insert 0).subset (by
    intro t ht
    rcases ht.1.1.eq_or_lt with ht0|hp
    · exact Or.inl ht0.symm
    · exact Set.mem_insert_of_mem _ ((hflux t T).mpr ⟨hp,ht.1.2,ht.2⟩))
  refine ⟨hfin,?_⟩
  intro a L s
  obtain ⟨v,hv,hentry⟩ := hgap 0
  have hne : (samples H η T).Nonempty := ⟨v,⟨hv.1,(zero_add G ▸ hv.2).trans hT⟩,hentry⟩
  let f := fun t => orbitCircuitDistance H s (detuned a L T t)
  have hclosed := (hfin.image f).isClosed
  have hlow : BddBelow (f '' samples H η T) := ⟨0,by rintro _ ⟨_,_,rfl⟩; exact Metric.infDist_nonneg⟩
  exact hclosed.csInf_mem (hne.image f) hlow

/-- On almost every large physical prefix, vanishing scalar tolerances
recover every interval minimum uniformly over all origins, budgets and
bounded lengths. At the original crossing, the test is an equivalence
for the first return at each budget, with no exceptional tolerances. -/
theorem gaussian_original_detuned_wait :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget K
      (∀ M : ℝ, ∀ δ > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) (min (1/10) (δ/2)),
        ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, ∀ L ∈ Icc (0:ℝ) M, ∀ s : ℕ,
          |sampleMinimum H s η a L T-windowMinimum H s a L| ≤ δ) ∧
      ∃ σ > (0:ℝ), orbitCircuitDistance H P σ=9/80 ∧
        (∀ t ∈ Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        ∀ L ≥ (0:ℝ), ∀ s : ℕ,
          σ+L < PrecisionReturns.firstVisit H σ s (1/10) ↔ detunedClearance H s σ L := by
  obtain ⟨_,hm⟩ := gaussian_entry_meshes
  filter_upwards [hm,ReturnExcursions.OriginalWait.gaussian_original_scalar_midpoint_sign] with ω hw hc
  filter_upwards [hw,hc] with k hk hc
  intro K H P
  obtain ⟨σ,hσ,hlevel,hpre,_⟩ := hc
  refine ⟨uniform_approximation H hk.1,σ,hσ,hlevel,hpre,?_⟩
  intro L hL s
  rw [wait_iff_minimum H σ L hL s]
  let m := windowMinimum H s σ L
  change 1/10 < m ↔ _
  constructor
  · intro hg
    let δ := (m-1/10)/2
    have hδ : 0<δ := half_pos (sub_pos.mpr hg)
    refine ⟨δ,hδ,?_⟩
    intro η hη
    have hη' : η ∈ Ioc (0:ℝ) (min (1/10) (δ/2)) :=
      ⟨hη.1,le_min (hη.2.trans (min_le_left ..)) (by linarith only [hη.2.trans (min_le_right ..),hδ])⟩
    filter_upwards [uniform_approximation H hk.1 L δ hδ η hη'] with T hT
    have hp := (abs_le.mp (hT σ L ⟨hL,le_rfl⟩ s)).1
    change -δ ≤ _-m at hp
    dsimp only [δ] at hp ⊢
    linarith only [hp]
  · rintro ⟨δ,hδ,hclear⟩
    let η := min (1/10:ℝ) (δ/4)
    have hη : 0<η := lt_min (by norm_num) (by linarith only [hδ])
    have hh := uniform_approximation H hk.1 L (δ/2) (half_pos hδ) η
      ⟨hη,le_min (min_le_left ..) (by dsimp only [η]; linarith only [min_le_right (1/10:ℝ) (δ/4)])⟩
    obtain ⟨T,hT,hc⟩ := (hh.and (hclear η ⟨hη,le_rfl⟩)).exists
    have hp := (abs_le.mp (hT σ L ⟨hL,le_rfl⟩ s)).2
    change _-m ≤ δ/2 at hp
    linarith only [hp,hc,hδ]

#print axioms gaussian_sample_minimum_attained
#print axioms gaussian_original_detuned_wait
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.DetunedWindows
