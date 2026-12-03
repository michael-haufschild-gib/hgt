import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.CenteredOccupation.PrimeSubdivisions.Winding
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.CenteredOccupation.BoundedCharge.ScalarCapture
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.GaussianRate
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrecisionReturns.GaussianLaw
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.OrbitContacts

/-! # A physical lower bound on the first wait from its prime subdivisions -/

open Filter Set MeasureTheory Real Topology Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.AdaptiveSampling.CenteredOccupation.PrimeSubdivisions
open SharpOccupation
open private prefix_preimage from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.ArcLaw
noncomputable section

private theorem frequency_width {K : ℕ} (H : selfAdjoint (Register K)) (r : Fin K→Bool)
    (i : {j : Fin K→Bool // j≠r}) :
    |projectiveFrequency (fun j => -H.2.isHermitian.eigenvalues j) r i|≤circuitHamiltonianSpectralWidth H := by
  let E := H.2.isHermitian.eigenvalues
  change |-E i.val- -E r|≤univ.sup' univ_nonempty E-univ.inf' univ_nonempty E
  have lo (j : Fin K→Bool) := inf'_le E (mem_univ j)
  have hi (j : Fin K→Bool) := le_sup' E (mem_univ j)
  apply abs_le.mpr
  constructor <;> linarith only [lo r,hi r,lo i.val,hi i.val]

private theorem physical_floor {K : ℕ} (H : selfAdjoint (Register K)) (r : Fin K→Bool)
    {ε τ : ℝ} (hε : ε∈Ioo (0:ℝ) (sqrt 2)) (B : ℕ)
    (hc : HasAffineCubeFloor (projectiveFrequency (fun j => -H.2.isHermitian.eigenvalues j) r)
      τ (physicalArc ε) B) (u : ℝ) (s : ℕ) :
    (ENNReal.ofReal (physicalArc ε))^(2^K-1:ℕ)*(ENNReal.ofReal (1/2:ℝ))^B ≤
      atTop.liminf (fun M => timeLaw u τ M (visitSet H s ε)) := by
  let y := physicalArc ε
  let w := projectiveFrequency (fun j => -H.2.isHermitian.eigenvalues j) r
  obtain ⟨hy,htol⟩ := physicalArc_spec hε.1 hε.2
  have hh := hc u 0
  rw [Fintype.card_subtype_compl (fun j => j=r),Fintype.card_subtype_eq,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin] at hh
  apply hh.trans (liminf_le_liminf (Eventually.of_forall ?_))
  intro M
  rw [←prefix_preimage w u τ M (isOpen_arcBox 0 (fun _ => y)).measurableSet]
  apply measure_mono
  intro t ht
  have h := (zeroGateApproximation_iff_clock_shortArc H r t ⟨y,hy.1.le,hy.2.le⟩).mpr
    (centered_capture r hy.1 ht)
  change HasProjectiveCircuitApproximation K (zeroGateArcTolerance (physicalArc ε)) 0 (unitaryEvolution H.val t) at h
  rw [htol] at h
  obtain ⟨z,hz,C,hC,hfit⟩ := h
  exact ⟨z,hz,C,hC.trans (Nat.zero_le s),hfit⟩

private theorem wait_pos {K P s : ℕ} (H : selfAdjoint (Register K)) {σ ε : ℝ}
    (he : orbitCircuitDistance H P σ=9/80) (hs : s≤P) (hε : ε∈Ioc (0:ℝ) (1/10)) :
    0<PrecisionReturns.firstVisit H σ s ε-σ := by
  apply sub_pos.mpr
  apply (PhaseBoundary.FiniteCertificates.firstVisit_left_contact H s σ hε.1 ?_).1
  by_contra! h
  let U := unitaryEvolution H.val σ
  obtain ⟨z,hz,C,hC,hfit⟩ := (hasProjectiveCircuitApproximation_iff_infDist U s ε).mpr h
  have hh : orbitCircuitDistance H P σ≤ε := (hasProjectiveCircuitApproximation_iff_infDist U P ε).mp
    ⟨z,hz,C,hC.trans hs,hfit⟩
  linarith only [he,hh,hε.2]

/-- At the original crossing and first positive-budget return, all but finitely many
prime subdivision has a uniform scalar occupation floor at the very same
error. The product of any exceptional primes bounds the physical elapsed
time from below, in units of inverse spectral width. -/
theorem gaussian_prime_subdivision_wait :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let D := (2:ℕ)^K
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget K
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        ∀ s≤P, ∀ ε∈Ioc (0:ℝ) (1/10), let Δ := PrecisionReturns.firstVisit H σ s ε-σ
          let y := physicalArc ε
          let B := ⌈2/y⌉₊
          let A := (ENNReal.ofReal y)^(D-1)*(ENNReal.ofReal (1/2:ℝ))^B
          0<Δ ∧ ∃ Q : ℕ, 0<Q ∧ (Q=1 ∨ Q*(2*π)≤Δ*B*circuitHamiltonianSpectralWidth H) ∧
            (∀ p : ℕ, p.Prime → B≤p → ¬p∣Q → ∀ u : ℝ, ∀ j : ℕ,
              A≤atTop.liminf (fun M => timeLaw u (Δ/p) M (visitSet H j ε))) ∧
            ∀ S : Finset ℕ, S.Nonempty → (∀ p∈S, p.Prime ∧ B≤p ∧
              atTop.liminf (fun M => timeLaw σ (Δ/p) M (visitSet H s ε))<A) →
              (∏ p ∈ S, (p:ℝ))*(2*π)≤Δ*B*circuitHamiltonianSpectralWidth H := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective,PrecisionReturns.gaussian_first_crossing_precision_wait] with ω hmax hcross
  filter_upwards [hcross] with k hk
  intro K D H P
  obtain ⟨σ,hpos,he,hpre,_⟩ := hk
  refine ⟨σ,hpos,he,hpre,?_⟩
  intro s hs ε hε Δ y B A
  have hΔ : 0<Δ := wait_pos H he hs hε
  have hsmall : ε<sqrt 2 := hε.2.trans_lt ((by norm_num : (1/10:ℝ)<1).trans_le (Real.one_le_sqrt.mpr (by norm_num)))
  obtain ⟨hy,_⟩ := physicalArc_spec hε.1 hsmall
  let r : Fin K→Bool := fun _ => false
  let w := projectiveFrequency (fun j => -H.2.isHermitian.eigenvalues j) r
  have hi : RationallyIndependentFrequency w := maximallyProjectiveEnergy_projectiveFrequency_independent _
    (maximallyProjectiveEnergy_neg (hmax k)) r
  obtain ⟨Q,hQ,hsize,hgood⟩ := prime_cube_floor w hi hΔ.ne' (circuitHamiltonianSpectralWidth_nonneg H)
    (frequency_width H r) hy.1 (hy.2.le.trans (by norm_num)) B (Nat.le_ceil _)
  rw [abs_of_pos hΔ] at hsize
  have good (p : ℕ) (hp : p.Prime) (hb : B≤p) (hd : ¬p∣Q) (u : ℝ) (j : ℕ) :=
    physical_floor H r ⟨hε.1,hsmall⟩ B (hgood p hp hb hd) u j
  refine ⟨hΔ,Q,hQ,hsize,good,?_⟩
  intro S hS hbad
  have hm (p : ℕ) (hp : p∈S) : p∈Q.primeFactors := by
    obtain ⟨hpr,hb,hf⟩ := hbad p hp
    exact Nat.mem_primeFactors.mpr ⟨hpr,by
      by_contra hd
      exact hf.not_ge (good p hpr hb hd σ s),hQ.ne'⟩
  have hQ1 : Q≠1 := by
    obtain ⟨p,hp⟩ := hS
    intro h
    simpa [h] using hm p hp
  have hd := (prod_dvd_prod_of_subset S Q.primeFactors id (fun p hp => hm p hp)).trans (Nat.prod_primeFactors_dvd Q)
  have hnat : (∏ p ∈ S, p)≤Q := Nat.le_of_dvd hQ hd
  have hle : (∏ p ∈ S, (p:ℝ))≤(Q:ℝ) := by
    simpa only [Nat.cast_prod] using (Nat.cast_le (α:=ℝ)).mpr hnat
  exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans (hsize.resolve_left hQ1)

#print axioms gaussian_prime_subdivision_wait
end
end GaloisForLFunctions.HTGeometry.AdaptiveSampling.CenteredOccupation.PrimeSubdivisions
