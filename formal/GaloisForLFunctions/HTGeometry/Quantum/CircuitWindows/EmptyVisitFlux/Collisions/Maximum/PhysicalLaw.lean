import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Collisions.Maximum.ClosePair
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.DimensionBounds.HaarMoment
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.GaussianLaw
import GaloisForLFunctions.HTGeometry.OnsetRecurrenceIndependence
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.OrbitMaximumAtError

/-! # Peak complexity witnessed by arbitrarily late physical spectral collisions -/
open Filter MeasureTheory Set Topology Matrix UnitAddTorus
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions.Maximum
noncomputable section
open SharpOccupation
open private replace_eigenphase_linear from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.DimensionBounds.HaarMoment

private theorem cover_unordered {K : ℕ} (H : selfAdjoint (Register K))
    (hi : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues)
    (a ε : ℝ) (s : ℕ) {i j : Fin K→Bool} (hij : i≠j) (q : (Fin K→Bool)→UnitAddCircle) (hq : q i=q j) :
    let w := fun l => -H.2.isHermitian.eigenvalues l/(2*Real.pi)
    (∀ t, a<t → flow w t i=flow w t j → HasProjectiveCircuitApproximation K ε s (unitaryEvolution H.val t)) →
     HasProjectiveCircuitApproximation K ε s (packet H.2.isHermitian.eigenvectorUnitary q) := by
  intro w h
  let E := fun l => -H.2.isHermitian.eigenvalues l
  have he := (maximallyProjectiveEnergy_neg hi).injective.ne hij
  rcases lt_or_gt_of_ne he with h₁|h₁
  · exact cover_pair_packet H hi j i a ε s q hq.symm h₁ (fun t ht eq => h t ht eq.symm)
  · exact cover_pair_packet H hi i j a ε s q hq h₁ h

private theorem witness_at_precision {K : ℕ} (hK : 2≤K) (H : selfAdjoint (Register K))
    (hi : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) (a ε u : ℝ) (s : ℕ)
    (hu : ε+Real.pi/(2:ℝ)^K<orbitCircuitDistance H s u) :
    let w := fun l => -H.2.isHermitian.eigenvalues l/(2*Real.pi)
    ∃ t, max 0 a<t ∧ ¬Function.Injective (flow w t) ∧ ε<orbitCircuitDistance H s t := by
  intro w
  let V := H.2.isHermitian.eigenvectorUnitary
  let p := flow w u
  let D := (2:ℝ)^K
  let d := orbitCircuitDistance H s u
  have hd : 1<D := one_lt_pow₀ (by norm_num) (by omega)
  have hd₀ := zero_lt_one.trans hd
  have hπ : 0<2*Real.pi := by positivity
  have hg : (1:ℝ)/(2*D)<(d-ε)/(2*Real.pi) := by
    apply (div_lt_div_iff₀ (by positivity) hπ).mpr
    change ε+Real.pi/D<d at hu
    have h := (div_lt_iff₀ hd₀).mp (show Real.pi/D<d-ε by linarith only [hu])
    linarith only [h]
  have hh : (1:ℝ)/(2*D)<1/2 := (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith only [hd])
  obtain ⟨r,hr,hs⟩ := exists_between (lt_min hg hh)
  have hr₀ : 0<r := (by positivity : (0:ℝ)<1/(2*D)).trans hr
  have hmass : 1<D*(2*r) := by linarith only [(div_lt_iff₀ (by positivity : 0<2*D)).mp hr]
  obtain ⟨q,i,j,hij,heq,hclose⟩ := near_collision V p hr₀ (hs.trans_le (min_le_right ..)).le hmass
  by_contra hn
  have hq := cover_unordered H hi (max 0 a) ε s hij q heq (fun t ht eq => by
    apply (hasProjectiveCircuitApproximation_iff_infDist ..).mpr
    change orbitCircuitDistance H s t≤ε
    exact le_of_not_gt (fun h => hn ⟨t,ht,fun hinj => hij (hinj eq),h⟩))
  obtain ⟨z,hz,C,hC,hfit⟩ := hq
  have hU : packet V p=unitaryEvolution H.val u := packet_flow H u
  have htri := norm_sub_le_norm_sub_add_norm_sub (packet V p) (packet V q) (z • (C.eval : Register K))
  have hx : HasProjectiveCircuitApproximation K (ε+2*Real.pi*r) s (unitaryEvolution H.val u) := by
    refine ⟨z,hz,C,hC,?_⟩
    rw [←hU]
    exact htri.trans (by linarith only [hclose,hfit])
  have hdist : d≤ε+2*Real.pi*r := (hasProjectiveCircuitApproximation_iff_infDist ..).mp hx
  linarith only [hdist,(lt_div_iff₀ hπ).mp (hs.trans_le (min_le_left ..))]

/-- At every budget, testing actual positive collisions after any prescribed
origin loses at most π/D in the supremal distance from the circuit family. -/
theorem gaussian_collision_peak_precision :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let w := fun l => -H.2.isHermitian.eigenvalues l/(2*Real.pi)
      ∀ a ε u : ℝ, ∀ s : ℕ, ε+Real.pi/(2:ℝ)^K<orbitCircuitDistance H s u →
        ∃ t, max 0 a<t ∧ ¬Function.Injective (flow w t) ∧ ε<orbitCircuitDistance H s t := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hspec k
  intro K H w a ε u s hu
  exact witness_at_precision (by dsimp [K]; omega) H (hspec k) a ε u s hu

/-- At unchanged physical error, every chosen pair's late collision record
gets within the price of one eigenline rotation of the full orbit gate maximum. -/
theorem gaussian_every_pair_peak_same_error :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let w := fun l => -H.2.isHermitian.eigenvalues l/(2*Real.pi)
      ∀ a ε u : ℝ, ∀ s : ℕ, ¬HasProjectiveCircuitApproximation K ε (35*2^K+s) (unitaryEvolution H.val u) →
        ∀ i j : Fin K→Bool, i≠j → ∃ t, max 0 a<t ∧ flow w t i=flow w t j ∧
          ¬HasProjectiveCircuitApproximation K ε s (unitaryEvolution H.val t) := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hspec k
  intro K H w a ε u s hu i j hij
  let p := flow w u
  let q := Function.update p i (p j)
  let V := H.2.isHermitian.eigenvectorUnitary
  have hq : q i=q j := by simp [q,hij.symm]
  by_contra hn
  have hfit := cover_unordered H (hspec k) (max 0 a) ε s hij q hq (fun t ht eq => by
    by_contra hx
    exact hn ⟨t,ht,eq,hx⟩)
  have hc := replace_eigenphase_linear (by dsimp [K]; omega : 2≤K) V (fun l => norm_fourier_one (q l))
    (fun l => norm_fourier_one (p l)) i (fun l hl => by simp [q,hl]) hfit
  change HasProjectiveCircuitApproximation K ε (35*2^K+s) (packet V p) at hc
  exact hu ((packet_flow H u) ▸ hc)

private theorem misses_below_max {K s m : ℕ} (H : selfAdjoint (Register K)) {e : ℝ}
    (hm : IsRecurrentOrbitCircuitMaximumAt H e m) (hs : s < m) :
    ∃ u, ¬HasProjectiveCircuitApproximation K e s (unitaryEvolution H.val u) := by
  obtain ⟨G,w,_,hw,h⟩ := hm.2
  obtain ⟨u,_,hu⟩ := h 0
  refine ⟨u,?_⟩
  rintro ⟨z,hz,C,hC,hfit⟩
  exact hs.not_ge ((hu u ⟨le_rfl,le_add_of_nonneg_right hw.le⟩ z hz C hfit).trans hC)

/-- Every late collision record witnesses the actual recurrent orbit maximum
with either π/D tolerance slack or the additive cost of one eigenline phase. -/
theorem gaussian_collision_recurrent_maxima :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let w := fun l => -H.2.isHermitian.eigenvalues l/(2*Real.pi)
      ∀ ε>0, ∃ m n : ℕ, IsRecurrentOrbitCircuitMaximumAt H ε m ∧
        IsRecurrentOrbitCircuitMaximumAt H (ε+Real.pi/(2:ℝ)^K) n ∧
        (∀ (a : ℝ) (s : ℕ), s<n → ∃ t, max 0 a<t ∧ ¬Function.Injective (flow w t) ∧
           ¬HasProjectiveCircuitApproximation K ε s (unitaryEvolution H.val t)) ∧
        (∀ (a : ℝ) (s : ℕ), 35*2^K+s < m → ∀ i j : Fin K→Bool, i≠j →
          ∃ t, max 0 a<t ∧ flow w t i=flow w t j ∧
            ¬HasProjectiveCircuitApproximation K ε s (unitaryEvolution H.val t)) := by
  filter_upwards [gaussian_collision_peak_precision,gaussian_every_pair_peak_same_error] with ω hp hs k
  intro K H w ε hε
  have hK : 2≤K := by dsimp [K]; omega
  have hloc : HasPauliWeightAtMost (Fin K) 2 H :=
    hasPauliWeightAtMost_pathHamiltonian (pathPauliDisorderShell ω (k+1)) _
  obtain ⟨m,hm⟩ := twoLocal_exists_recurrent_maximum_at hK H hloc ε hε
  obtain ⟨n,hn⟩ := twoLocal_exists_recurrent_maximum_at hK H hloc (ε+Real.pi/(2:ℝ)^K) (by positivity)
  refine ⟨m,n,hm,hn,?_,?_⟩
  · intro a s hsn
    obtain ⟨u,hu⟩ := misses_below_max H hn hsn
    have hh : ε+Real.pi/(2:ℝ)^K<orbitCircuitDistance H s u :=
      lt_of_not_ge (fun h => hu ((hasProjectiveCircuitApproximation_iff_infDist ..).mpr h))
    obtain ⟨t,ht,hc,hf⟩ := hp k a ε u s hh
    exact ⟨t,ht,hc,fun hv => hf.not_ge ((hasProjectiveCircuitApproximation_iff_infDist ..).mp hv)⟩
  · intro a s hsm
    obtain ⟨u,hu⟩ := misses_below_max H hm hsm
    exact hs k a ε u s hu

#print axioms gaussian_collision_recurrent_maxima
#print axioms gaussian_collision_peak_precision
#print axioms gaussian_every_pair_peak_same_error
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions.Maximum
