import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.DetunedWindows.Reconstruction

/-! # One-sided and endpoint-clipped meshes for detuned entry clocks -/

open Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.DetunedWindows
open SharpOccupation ReturnSpacing.PhysicalComponents
noncomputable section
open private compressed from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.DetunedWindows.Reconstruction

private theorem gate_error {K : ℕ} (H : selfAdjoint (Register K)) {η u t v D : ℝ}
    (ht : Entry (visitSet H 0 η) t) (hnear : |u-v| ≤ D) (s : ℕ) :
    |orbitCircuitDistance H s (u+t)-orbitCircuitDistance H s v| ≤ η+(circuitHamiltonianSpectralWidth H/2)*D := by
  obtain ⟨c,hc,hl⟩ := orbitCircuitDistance_lipschitz_spectralWidth H s
  have hh := hl.dist_le_mul u v
  rw [Real.dist_eq,Real.dist_eq,hc] at hh
  exact (abs_sub_le _ (orbitCircuitDistance H s u) _).trans (add_le_add
    (TrajectoryProfiles.scalar_shift_all_distances H ht.1 s u)
    (hh.trans (mul_le_mul_of_nonneg_left hnear (div_nonneg (circuitHamiltonianSpectralWidth_nonneg H) zero_le_two))))

/-- An entry in a prescribed one-sided search interval
reads at or after the target, with temporal delay at most δG. -/
theorem next_sample {K : ℕ} (H : selfAdjoint (Register K)) {η G : ℝ}
    (hgaps : ∀ b : ℝ, ∃ t ∈ Icc b (b+G), Entry (visitSet H 0 η) t) (δ : ℝ) (hδ : 0<δ) (a v : ℝ) :
    ∃ t ∈ Icc ((v-a)/δ) ((v-a)/δ+G), Entry (visitSet H 0 η) t ∧
      v ≤ a+δ*t ∧ a+δ*t ≤ v+δ*G ∧ ∀ s : ℕ,
        |orbitCircuitDistance H s (a+(1+δ)*t)-orbitCircuitDistance H s v| ≤
          η+(circuitHamiltonianSpectralWidth H/2)*(δ*G) := by
  obtain ⟨t,ht,hent⟩ := hgaps ((v-a)/δ)
  have hcancel : δ*((v-a)/δ)=v-a := by field_simp
  have hlo : v≤a+δ*t := by linarith only [mul_le_mul_of_nonneg_left ht.1 hδ.le,hcancel]
  have hup : a+δ*t≤v+δ*G := by linarith only [mul_le_mul_of_nonneg_left ht.2 hδ.le,hcancel]
  refine ⟨t,ht,hent,hlo,hup,?_⟩
  intro s
  rw [show a+(1+δ)*t=(a+δ*t)+t by ring]
  exact gate_error H hent (by rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith only [hup]) s

/-- Endpoint clipping guarantees an entry in the observation interval and
controls both compressed date and detuned reading for the same witness. -/
theorem recover_time {K : ℕ} (H : selfAdjoint (Register K)) {η G T : ℝ} (hG : 0<G)
    (hgaps : ∀ b : ℝ, ∃ t ∈ Icc b (b+G), Entry (visitSet H 0 η) t)
    (hT : G≤T) (a L : ℝ) (hL : 0≤L) (v : ℝ) (hv : v∈Icc a (a+L)) :
    ∃ t ∈ samples H η T, |a+L/T*t-v| ≤ L/T*G ∧ ∀ s : ℕ,
      |orbitCircuitDistance H s (detuned a L T t)-orbitCircuitDistance H s v| ≤ η+meshError H L G T := by
  have hTp := hG.trans_le hT
  obtain ⟨y,hy,rfl⟩ := compressed hL hTp hv
  let b := min y (T-G)
  obtain ⟨t,ht,he⟩ := hgaps b
  have h0 : 0≤t := (le_min hy.1 (sub_nonneg.mpr hT)).trans ht.1
  have hup : t≤T := by linarith only [ht.2,(min_le_right y (T-G) : b≤T-G)]
  have hty : |t-y| ≤ G := by
    refine abs_le.mpr ⟨?_,by linarith only [ht.2,(min_le_left y (T-G) : b≤y)]⟩
    rcases le_total y (T-G) with h|h
    · linarith only [(min_eq_left h : b=y),ht.1,hG]
    · linarith only [(min_eq_right h : b=T-G),ht.1,hy.2]
  have hnear : |(a+L/T*t)-(a+L/T*y)| ≤ L/T*G := by
    rw [add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_nonneg (div_nonneg hL hTp.le)]
    exact mul_le_mul_of_nonneg_left hty (div_nonneg hL hTp.le)
  refine ⟨t,⟨⟨h0,hup⟩,he⟩,hnear,?_⟩
  intro s
  rw [detuned,show a+(1+L/T)*t=(a+L/T*t)+t by ring]
  exact gate_error H he hnear s

#print axioms next_sample
#print axioms recover_time
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.DetunedWindows
