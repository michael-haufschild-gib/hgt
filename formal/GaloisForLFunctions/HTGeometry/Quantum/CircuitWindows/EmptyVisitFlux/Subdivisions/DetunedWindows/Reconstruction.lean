import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.TrajectoryProfiles.ScalarDistance
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.IntervalMinima.RecordHeights
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnSpacing.PhysicalComponents.RecordCount

/-! # Finite-window reconstruction from detuned entry samples -/

open Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.DetunedWindows
open SharpOccupation ReturnSpacing.PhysicalComponents
noncomputable section

/-- Observation date at detuning L/T from exact replay of the entry t. -/
def detuned (a L T t : ℝ) := a+(1+L/T)*t

/-- Only genuine entries into the scalar tube count, including isolated contacts. -/
def samples {K : ℕ} (H : selfAdjoint (Register K)) (η T : ℝ) : Set ℝ :=
  {t | t∈Icc 0 T ∧ Entry (visitSet H 0 η) t}

/-- Infimum of the actual circuit defects read at detuned entry dates. -/
def sampleMinimum {K : ℕ} (H : selfAdjoint (Register K)) (s : ℕ) (η a L T : ℝ) : ℝ :=
  sInf ((fun t => orbitCircuitDistance H s (detuned a L T t)) '' samples H η T)

/-- Minimum physical defect over the closed interval of length L≥0. -/
def windowMinimum {K : ℕ} (H : selfAdjoint (Register K)) (s : ℕ) (a L : ℝ) : ℝ :=
  orbitCircuitDistance H s (AccuracyScales.IntervalMinima.bestDate H s a L)

/-- Error due to the largest entry gap after compression into the physical interval. -/
def meshError {K : ℕ} (H : selfAdjoint (Register K)) (L G T : ℝ) :=
  (circuitHamiltonianSpectralWidth H/2)*(L/T*G)

/-- Every detuned observation has a physical comparison at its compressed date. -/
theorem reading_error {K : ℕ} (H : selfAdjoint (Register K)) (s : ℕ) (η a L T t : ℝ)
    (ht : t∈samples H η T) :
    |orbitCircuitDistance H s (detuned a L T t)-orbitCircuitDistance H s (a+L/T*t)| ≤ η := by
  rw [detuned,show a+(1+L/T)*t=(a+L/T*t)+t by ring]
  exact TrajectoryProfiles.scalar_shift_all_distances H ht.2.1 s _

private theorem compressed {a L T : ℝ} (hL : 0≤L) (hT : 0<T) {v : ℝ}
    (hv : v∈Icc a (a+L)) : ∃ y ∈ Icc 0 T, v=a+L/T*y := by
  have hLT : L/T*T=L := div_mul_cancel₀ L hT.ne'
  rcases hL.eq_or_lt with h|h
  · exact ⟨0,⟨le_rfl,hT.le⟩,by rw [mul_zero,add_zero]; linarith only [hv.1,hv.2,h]⟩
  let c := L/T
  have hc : 0<c := div_pos h hT
  refine ⟨(v-a)/c,⟨div_nonneg (sub_nonneg.mpr hv.1) hc.le,(div_le_iff₀ hc).mpr ?_⟩,?_⟩
  · rw [mul_comm]; linarith only [hLT,hv.2]
  · change v=a+c*((v-a)/c)
    field_simp
    ring

private theorem compressed_mem {a L T t : ℝ} (hL : 0≤L) (hT : 0<T)
    (ht : t∈Icc 0 T) : a+L/T*t ∈ Icc a (a+L) := by
  have hc := div_nonneg hL hT.le
  refine ⟨le_add_of_nonneg_right (mul_nonneg hc ht.1),add_le_add le_rfl ?_⟩
  exact (mul_le_mul_of_nonneg_left ht.2 hc).trans_eq (div_mul_cancel₀ L hT.ne')

/-- One genuine entry simultaneously recovers all budgets at any prescribed
physical date. Clipping the search origin keeps endpoint samples inside [0,T]. -/
theorem recover_date {K : ℕ} (H : selfAdjoint (Register K)) {η G T : ℝ} (hG : 0<G)
    (hgaps : ∀ b : ℝ, ∃ t ∈ Icc b (b+G), Entry (visitSet H 0 η) t)
    (hT : G≤T) (a L : ℝ) (hL : 0≤L) (v : ℝ) (hv : v∈Icc a (a+L)) :
    ∃ t ∈ samples H η T, ∀ s : ℕ,
      |orbitCircuitDistance H s (detuned a L T t)-orbitCircuitDistance H s v| ≤ η+meshError H L G T := by
  have hTp := hG.trans_le hT
  obtain ⟨y,hy,rfl⟩ := compressed hL hTp hv
  let b := min y (T-G)
  obtain ⟨t,ht,hent⟩ := hgaps b
  have hb : 0≤b := le_min hy.1 (sub_nonneg.mpr hT)
  have htT : t≤T := by linarith only [ht.2,(min_le_right y (T-G) : b≤T-G)]
  have hsample : t∈samples H η T := ⟨⟨hb.trans ht.1,htT⟩,hent⟩
  have hdiff : |t-y| ≤ G := by
    refine abs_le.mpr ⟨?_,by linarith only [ht.2,(min_le_left y (T-G) : b≤y)]⟩
    rcases le_total y (T-G) with h|h
    · have eq : b=y := min_eq_left h
      linarith only [eq,ht.1,hG]
    · have eq : b=T-G := min_eq_right h
      linarith only [eq,ht.1,hy.2]
  refine ⟨t,hsample,?_⟩
  intro s
  obtain ⟨v,hv,hlip⟩ := orbitCircuitDistance_lipschitz_spectralWidth H s
  have he := hlip.dist_le_mul (a+L/T*t) (a+L/T*y)
  rw [Real.dist_eq,Real.dist_eq,add_sub_add_left_eq_sub,←mul_sub,abs_mul,
    abs_of_nonneg (div_nonneg hL hTp.le),hv] at he
  have hmesh := he.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff
    (div_nonneg hL hTp.le)) (div_nonneg (circuitHamiltonianSpectralWidth_nonneg H) zero_le_two))
  exact (abs_sub_le _ (orbitCircuitDistance H s (a+L/T*t)) _).trans
    (add_le_add (reading_error H s η a L T t hsample) hmesh)

/-- The lower estimate costs only scalar tolerance. The upper estimate also
pays for the distance from the physical minimizer to the nearest sample. -/
theorem minimum_bounds {K : ℕ} (H : selfAdjoint (Register K)) {η G T : ℝ} (hG : 0<G)
    (hgaps : ∀ b : ℝ, ∃ t ∈ Icc b (b+G), Entry (visitSet H 0 η) t)
    (hT : G≤T) (a L : ℝ) (hL : 0≤L) (s : ℕ) :
    sampleMinimum H s η a L T ∈ Icc (windowMinimum H s a L-η)
      (windowMinimum H s a L+η+meshError H L G T) := by
  let v := AccuracyScales.IntervalMinima.bestDate H s a L
  have hm := AccuracyScales.IntervalMinima.bestDate_spec H s a L
  rw [max_eq_left hL] at hm
  obtain ⟨t,ht,happrox⟩ := recover_date H hG hgaps hT a L hL v hm.1
  let A := (fun t => orbitCircuitDistance H s (detuned a L T t)) '' samples H η T
  have hmem : orbitCircuitDistance H s (detuned a L T t) ∈ A := ⟨t,ht,rfl⟩
  have hb : BddBelow A := ⟨0,by rintro _ ⟨u,_,rfl⟩; exact Metric.infDist_nonneg⟩
  constructor
  · apply le_csInf (s:=A) ⟨_,hmem⟩
    rintro _ ⟨u,hu,rfl⟩
    have hlow := hm.2 _ (compressed_mem hL (hG.trans_le hT) hu.1)
    have he := (abs_le.mp (reading_error H s η a L T u hu)).1
    change orbitCircuitDistance H s v-η ≤ _
    linarith only [hlow,he]
  · refine (csInf_le hb hmem).trans ?_
    have hh := (abs_le.mp (happrox s)).2
    change _ ≤ orbitCircuitDistance H s v+η+_
    linarith only [hh]

end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.DetunedWindows
