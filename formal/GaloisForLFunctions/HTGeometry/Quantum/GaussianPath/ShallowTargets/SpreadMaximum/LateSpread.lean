import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadMaximum.FitWeights
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadPlateau.SpreadOccupation

/-!
# At late dates the spread is within a constant of K

Let H have energies without balanced integer relations, L ⊆ A sets of sites
with the R-thickening of L inside A, and g(t) the weight inside A of the
images U_t P U_t^* of the 4^{|L|} words P inside L. At a date where some
unitary of spread R is within ε of U_t up to a phase, g(t) ≥ 4^{|L|}(1 - 4ε²).
The long-time mean of g is at most 4^{|L|} 2^{|A|-K} + 2^{|L|}: the off-diagonal
part by the mixed subsystem Parseval bound and the conserved part by Parseval
in each eigenvector. By Markov's inequality the fit dates have long-time
density at most

  (2^{|A|-K} + 2^{-|L|})/(1 - 4ε²).

With L the first r sites and A the first K - r sites: fits of spread K - 2r
occupy a fraction of late dates below 2^{1-r}/(1 - 4ε²). No eigenvector input
enters, and on the Gaussian chain this holds almost surely on every prefix.
-/

open Filter MeasureTheory Set Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadMaximum
open UntouchedSites.ErrorLaw SpreadPlateau SharpOccupation
noncomputable section

variable {n : ℕ}

/-- Weight inside A of the images at date t of all words inside L. -/
def lightConeWeight (H : selfAdjoint (Register n)) (L A : Finset (Fin n)) (t : ℝ) : ℝ :=
  ∑ Q : {s // s ∈ L} → Option (Fin 3), ∑ Q' : {s // s ∈ A} → Option (Fin 3),
    ‖pauliCoeff (unitaryEvolution H.val t*finitePauliMatrix (extendWord L Q)*
      star (unitaryEvolution H.val t)) (extendWord A Q')‖^2

theorem continuous_lightConeWeight (H : selfAdjoint (Register n)) (L A : Finset (Fin n)) :
    Continuous (lightConeWeight H L A) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_image_weight H.2.isHermitian _ _

theorem lightConeWeight_nonneg (H : selfAdjoint (Register n)) (L A : Finset (Fin n)) (t : ℝ) :
    0 ≤ lightConeWeight H L A t := by
  unfold lightConeWeight
  positivity

private theorem card_words (L : Finset (Fin n)) :
    Fintype.card ({s // s ∈ L} → Option (Fin 3)) = 4^L.card := by
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_coe]

/-- At a date with a fit of spread R the light-cone weight is at least 4^{|L|}(1 - 4ε²). -/
theorem le_lightConeWeight (H : selfAdjoint (Register n)) {R : ℕ} {L A : Finset (Fin n)}
    (hLA : thicken R L ⊆ A) {ε t : ℝ} (ht : t ∈ spreadVisitSet H R ε) :
    (4:ℝ)^L.card*(1-4*ε^2) ≤ lightConeWeight H L A t := by
  obtain ⟨c, hc, V, hV, hs, he⟩ := ht
  have hU := unitaryEvolution_mem_unitary H.2 t
  calc (4:ℝ)^L.card*(1-4*ε^2) = ∑ _Q : {s // s ∈ L} → Option (Fin 3), (1-4*ε^2) := by
        rw [Finset.sum_const, Finset.card_univ, card_words, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ lightConeWeight H L A t :=
        Finset.sum_le_sum fun Q _ => fit_weight hLA hU hV hs hc he Q

/-- **Markov step.** The fraction of fit dates is at most the window mean of the
light-cone weight over 4^{|L|}(1 - 4ε²). -/
theorem spreadFraction_le_mean (H : selfAdjoint (Register n)) {R : ℕ} {L A : Finset (Fin n)}
    (hLA : thicken R L ⊆ A) {ε : ℝ} (hε : 4*ε^2 < 1) {a T : ℝ} (hT : a < T) :
    spreadFraction H R ε a T ≤
      ((∫ t in a..T, lightConeWeight H L A t)/(T-a))/((4:ℝ)^L.card*(1-4*ε^2)) := by
  have hc : 0 < (4:ℝ)^L.card*(1-4*ε^2) := mul_pos (by positivity) (by linarith only [hε])
  have hsub : spreadVisitSet H R ε ∩ Icc a T ⊆
      {t | (4:ℝ)^L.card*(1-4*ε^2) ≤ lightConeWeight H L A t} ∩ Icc a T :=
    inter_subset_inter_left _ fun t ht => le_lightConeWeight H hLA ht
  have h1 := measureReal_mono (μ := volume) hsub (measure_ne_top_of_subset inter_subset_right
    measure_Icc_lt_top.ne)
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (Icc a T))
    (ae_of_all _ fun t => lightConeWeight_nonneg H L A t)
    (show IntegrableOn (lightConeWeight H L A) (Icc a T) volume from
      (continuous_lightConeWeight H L A).integrableOn_Icc) ((4:ℝ)^L.card*(1-4*ε^2))
  rw [measureReal_def, Measure.restrict_apply' measurableSet_Icc, ← measureReal_def,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le] at hmk
  have h2 : volume.real (spreadVisitSet H R ε ∩ Icc a T) ≤
      (∫ t in a..T, lightConeWeight H L A t)/((4:ℝ)^L.card*(1-4*ε^2)) := by
    rw [le_div_iff₀ hc]
    calc volume.real (spreadVisitSet H R ε ∩ Icc a T)*((4:ℝ)^L.card*(1-4*ε^2))
        ≤ volume.real ({t | (4:ℝ)^L.card*(1-4*ε^2) ≤ lightConeWeight H L A t} ∩ Icc a T)*
            ((4:ℝ)^L.card*(1-4*ε^2)) := mul_le_mul_of_nonneg_right h1 hc.le
      _ ≤ _ := by rw [mul_comm]; exact hmk
  unfold spreadFraction
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right h2 (sub_pos.mpr hT).le

/-- Window means of the light-cone weight converge, term by term. -/
theorem tendsto_mean_lightConeWeight (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) (L A : Finset (Fin n))
    (a : ℝ) :
    Tendsto (fun T : ℝ => (∫ t in a..T, lightConeWeight H L A t)/(T-a)) atTop
      (𝓝 (∑ Q : {s // s ∈ L} → Option (Fin 3), ∑ Q' : {s // s ∈ A} → Option (Fin 3),
        meanWeight H.2.isHermitian (finitePauliMatrix (extendWord L Q)) (extendWord A Q'))) := by
  have hcont (Q : {s // s ∈ L} → Option (Fin 3)) (Q' : {s // s ∈ A} → Option (Fin 3)) :=
    continuous_image_weight H.2.isHermitian (finitePauliMatrix (extendWord L Q)) (extendWord A Q')
  refine (tendsto_finsetSum _ fun Q _ => tendsto_finsetSum _ fun Q' _ =>
    tendsto_mean_image_weight H.2.isHermitian hmax _ _ a).congr fun T => ?_
  unfold lightConeWeight
  rw [intervalIntegral.integral_finsetSum fun Q _ =>
    (continuous_finsetSum _ fun Q' _ => hcont Q Q').intervalIntegrable _ _, Finset.sum_div]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [intervalIntegral.integral_finsetSum fun Q' _ => (hcont Q Q').intervalIntegrable _ _,
    Finset.sum_div]

/-- The limit is at most 4^{|L|} 2^{|A|-K} + 2^{|L|}. -/
theorem mean_lightConeWeight_le (H : selfAdjoint (Register n)) (L A : Finset (Fin n)) :
    ∑ Q : {s // s ∈ L} → Option (Fin 3), ∑ Q' : {s // s ∈ A} → Option (Fin 3),
        meanWeight H.2.isHermitian (finitePauliMatrix (extendWord L Q)) (extendWord A Q') ≤
      (4:ℝ)^L.card*((2:ℝ)^A.card/(2:ℝ)^n)+(2:ℝ)^L.card := by
  have h1 (Q : {s // s ∈ L} → Option (Fin 3)) :
      ∑ Q' : {s // s ∈ A} → Option (Fin 3),
          meanWeight H.2.isHermitian (finitePauliMatrix (extendWord L Q)) (extendWord A Q') ≤
        (2:ℝ)^A.card/(2:ℝ)^n+diagMass H.2.isHermitian (finitePauliMatrix (extendWord L Q)) := by
    have h := sum_meanWeight_le H.2.isHermitian (finitePauliMatrix_mem_unitary (extendWord L Q)) A
    rwa [Fintype.card_fin] at h
  calc _ ≤ ∑ Q : {s // s ∈ L} → Option (Fin 3),
        ((2:ℝ)^A.card/(2:ℝ)^n+diagMass H.2.isHermitian (finitePauliMatrix (extendWord L Q))) :=
        Finset.sum_le_sum fun Q _ => h1 Q
    _ = (4:ℝ)^L.card*((2:ℝ)^A.card/(2:ℝ)^n)+∑ Q : {s // s ∈ L} → Option (Fin 3),
          diagMass H.2.isHermitian (finitePauliMatrix (extendWord L Q)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_words, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ _ := add_le_add le_rfl (sum_diagMass_le H.2.isHermitian L)

/-- **Light-cone bound on fits.** Fits of spread R, with the R-thickening of L
inside A, occupy eventually less than any b above (2^{|A|-K} + 2^{-|L|})/(1 - 4ε²)
of the observation window. -/
theorem spreadFraction_eventually_lt_lightCone (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) {R : ℕ}
    {L A : Finset (Fin n)} (hLA : thicken R L ⊆ A) {ε : ℝ} (hε : 4*ε^2 < 1) (a : ℝ) {b : ℝ}
    (hb : ((2:ℝ)^A.card/2^n+1/2^L.card)/(1-4*ε^2) < b) :
    ∀ᶠ T : ℝ in atTop, spreadFraction H R ε a T < b := by
  have hκ : 0 < 1-4*ε^2 := by linarith only [hε]
  have hc : 0 < (4:ℝ)^L.card*(1-4*ε^2) := mul_pos (by positivity) hκ
  have hΛ : ∑ Q : {s // s ∈ L} → Option (Fin 3), ∑ Q' : {s // s ∈ A} → Option (Fin 3),
      meanWeight H.2.isHermitian (finitePauliMatrix (extendWord L Q)) (extendWord A Q') <
        b*((4:ℝ)^L.card*(1-4*ε^2)) := by
    rw [div_lt_iff₀ hκ] at hb
    have h4 : (4:ℝ)^L.card = 2^L.card*2^L.card := by rw [← mul_pow]; norm_num
    have h2L : (0:ℝ) < 2^L.card := by positivity
    calc _ ≤ (4:ℝ)^L.card*((2:ℝ)^A.card/(2:ℝ)^n)+(2:ℝ)^L.card := mean_lightConeWeight_le H L A
      _ = (4:ℝ)^L.card*((2:ℝ)^A.card/2^n+1/2^L.card) := by
          rw [h4]
          field_simp
      _ < (4:ℝ)^L.card*(b*(1-4*ε^2)) := mul_lt_mul_of_pos_left hb (by positivity)
      _ = b*((4:ℝ)^L.card*(1-4*ε^2)) := by ring
  filter_upwards [(tendsto_mean_lightConeWeight H hmax L A a).eventually_lt_const hΛ,
    eventually_gt_atTop a] with T hT hTa
  calc spreadFraction H R ε a T
      ≤ ((∫ t in a..T, lightConeWeight H L A t)/(T-a))/((4:ℝ)^L.card*(1-4*ε^2)) :=
        spreadFraction_le_mean H hLA hε hTa
    _ < b := by
        rw [div_lt_iff₀ hc]
        exact hT

/-- The first m sites. -/
def firstSites (n m : ℕ) : Finset (Fin n) := Finset.univ.filter fun s => (s:ℕ) < m

theorem card_firstSites {m : ℕ} (h : m ≤ n) : (firstSites n m).card = m := by
  have e : firstSites n m = (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb h) := by
    ext s
    simp only [firstSites, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    constructor
    · intro hs
      exact ⟨⟨s, hs⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.2
  rw [e, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem thicken_firstSites_subset {R m d : ℕ} (h : m+R+d ≤ n) :
    thicken R (firstSites n m) ⊆ firstSites n (n-d) := by
  intro v hv
  obtain ⟨s, hs, hvs, -⟩ := mem_thicken.mp hv
  simp only [firstSites, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  omega

/-- **Spread deficit bound.** With m + R + d ≤ K, fits of spread R occupy
eventually less than any b above (2^{-d} + 2^{-m})/(1 - 4ε²). -/
theorem spreadFraction_eventually_lt_deficit (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) {R m d : ℕ}
    (h : m+R+d ≤ n) {ε : ℝ} (hε : 4*ε^2 < 1) (a : ℝ) {b : ℝ}
    (hb : (1/2^d+1/2^m)/(1-4*ε^2) < b) :
    ∀ᶠ T : ℝ in atTop, spreadFraction H R ε a T < b := by
  refine spreadFraction_eventually_lt_lightCone H hmax (thicken_firstSites_subset h) hε a ?_
  have h2 : (2:ℝ)^(n-d)/2^n = 1/2^d := by
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add,
      Nat.sub_add_cancel (by omega : d ≤ n)]
  rw [card_firstSites (by omega : n-d ≤ n), card_firstSites (by omega : m ≤ n), h2]
  exact hb

/-- **The spread is within a constant of K.** Fits of spread R ≤ K - 2r occupy
eventually less than any b above 2^{1-r}/(1 - 4ε²) of the late dates. -/
theorem spreadFraction_eventually_lt_two_pow (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) {R r : ℕ} (h : R+2*r ≤ n)
    {ε : ℝ} (hε : 4*ε^2 < 1) (a : ℝ) {b : ℝ} (hb : 2/2^r/(1-4*ε^2) < b) :
    ∀ᶠ T : ℝ in atTop, spreadFraction H R ε a T < b :=
  spreadFraction_eventually_lt_deficit H hmax (m := r) (d := r) (by omega) hε a
    (by rwa [show (1:ℝ)/2^r+1/2^r = 2/2^r by ring])

/-- **Late spread on the Gaussian chain.** Almost surely, on every prefix of K
sites, every error ε < 1/2 and every r with R + 2r ≤ K: the fits of spread R
occupy eventually less than any b above 2^{1-r}/(1 - 4ε²) of the window [a, T]. -/
theorem gaussian_spread_near_maximum :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let N := k+3
      let H : selfAdjoint (Register N) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)), isSelfAdjoint_pathHamiltonian _⟩
      ∀ R r : ℕ, R+2*r ≤ N → ∀ ε : ℝ, 4*ε^2 < 1 → ∀ a b : ℝ, 2/2^r/(1-4*ε^2) < b →
        ∀ᶠ T : ℝ in atTop, spreadFraction H R ε a T < b := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hω
  intro k N H R r h ε hε a b hb
  exact spreadFraction_eventually_lt_two_pow H (hω k) h hε a hb

#print axioms gaussian_spread_near_maximum

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadMaximum
