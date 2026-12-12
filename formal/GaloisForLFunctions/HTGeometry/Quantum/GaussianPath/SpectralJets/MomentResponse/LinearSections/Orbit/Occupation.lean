import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Orbit.Gaussian
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Occupation

/-! # Exponentially small affordable fractions on exponential records

Only charges of height three enter the four-term test. This keeps
the observation exponent linear in the number of spins. -/

open Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Orbit
open SharpOccupation FiniteDates
noncomputable section

open private diagonal_fit net_fit from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Tubes

variable {K : ℕ}

/-- All origins and lengths share the same spectral section. -/
theorem tube_bound (H : selfAdjoint (Register K)) {d : ℕ}
    {δ : ℝ} (hδ : 0 < δ) (h : sectionAt d H.2.isHermitian.eigenvalues δ)
    (F : Finset ℂ) (hF : ∀ u : ℂ, ‖u‖ = 1 → ∃ z ∈ F, ‖u-z‖ ≤ 1/80)
    (s : ℕ) {ε : ℝ} (hε : ε ≤ 11/80) (u T : ℝ) (hT : 0 < T)
    (hpay : 2*((4:ℝ)^d)^2 ≤ T*δ) :
    volume.real (visitSet H s ε ∩ Set.Icc u (u+T)) ≤
      (F.card:ℝ)*atMostQuarterCircuitEntropyBound K s * (3/(3:ℝ)^(d-d/8))*T := by
  classical
  obtain ⟨S,f,hS,hs⟩ := h
  let V := H.2.isHermitian.eigenvectorUnitary
  let I := Kept S
  let E (i : I) := H.2.isHermitian.eigenvalues (f i.val)
  let P := (↥F) × (↥(atMostQuarterCircuitNet K s))
  let w (p : P) (i : I) := p.1.val * (V⁻¹*p.2.val*V).val (f i.val) (f i.val)
  let A (p : P) := hits E (w p) ∩ Set.Icc u (u+T)
  have hsub : visitSet H s ε ∩ Set.Icc u (u+T) ⊆ ⋃ p : P, A p := by
    rintro t ⟨hv,ht'⟩
    obtain ⟨c,W,hw⟩ := net_fit H hε hv F hF
    exact Set.mem_iUnion.mpr ⟨(c,W),fun i => diagonal_fit H W.val c.val t hw (f i.val),ht'⟩
  have hf : volume (⋃ p : P, A p) ≠ ⊤ :=
    measure_ne_top_of_subset (Set.iUnion_subset fun _ => Set.inter_subset_right) measure_Icc_lt_top.ne
  have hd : Fintype.card I = d-S.card := kept_size S
  have hprice : 2*((4:ℝ)^Fintype.card I)^2 ≤ T*δ := by
    apply le_trans _ hpay
    have : Fintype.card I ≤ d := by omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) this) _) (by norm_num)
  have hj (p : P) : volume.real (A p) ≤ 3/(3:ℝ)^(d-d/8)*T := by
    refine (hits_duration E (w p) hδ
      (fun _ _ hn => word_gap hs hn) hT hprice u).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))) hT.le
  apply (measureReal_mono hsub hf).trans ((measureReal_iUnion_fintype_le A).trans _)
  apply (Finset.sum_le_sum (fun p _ => hj p)).trans
  have hp : (Fintype.card P:ℝ) ≤ (F.card:ℝ)*atMostQuarterCircuitEntropyBound K s := by
    simp only [P,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (atMostQuarterCircuitNet_card_real_le ..) (by positivity)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity)) hT.le

/-- A translated record, with slack in the simulation error. -/
def sparse {K : ℕ} (H : selfAdjoint (Register K)) : Prop :=
  ∀ s ≤ budget K, ∀ ε ≤ (11/80:ℝ), ∀ u T : ℝ, horizon K ≤ T →
    volume.real (visitSet H s ε ∩ Icc u (u+T)) ≤ 1/(2:ℝ)^(K+K/8)*T

theorem sparse_of_section :
    ∀ᶠ K : ℕ in atTop, ∀ H : selfAdjoint (Register K),
      sectionAt K H.2.isHermitian.eigenvalues (r K^19) → sparse H := by
  obtain ⟨F,_,hf⟩ := scalar_net
  filter_upwards [eventually_ge_atTop (128*(F.card+1))] with K hK
  intro H h s hs ε hε u T hT
  have hp : 0 < K := by omega
  have ht : 0 < T := lt_of_lt_of_le (by unfold horizon; positivity) hT
  exact (tube_bound H (pow_pos (r_pos K) 19) h F hf s hε u T ht
    (horizon_price hp hT)).trans
    (mul_le_mul_of_nonneg_right (entropy_price hK hs) ht.le)

/-- The same realization, simultaneously for every interval of length
at least 2^(390000 K), every smaller budget and every tighter tolerance. -/
theorem gaussian_sparse :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      sparse (K:=k+3) ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
        isSelfAdjoint_pathHamiltonian _⟩ := by
  filter_upwards [gaussian_separation] with ω hw
  filter_upwards [hw,(tendsto_add_atTop_nat 3).eventually sparse_of_section] with k hk hs
  exact hs _ hk

theorem sparse.shift {K : ℕ} {H : selfAdjoint (Register K)} (h : sparse H)
    {s : ℕ} (hs : s ≤ budget K) {ε : ℝ} (he : ε ≤ 11/80) (o u T : ℝ) (ht : horizon K ≤ T) :
    volume.real ({v | o+v ∈ visitSet H s ε} ∩ Icc u (u+T)) ≤
      1/(2:ℝ)^(K+K/8)*T := by
  let A := visitSet H s ε ∩ Icc (o+u) (o+u+T)
  have hsub : {v | o+v ∈ visitSet H s ε} ∩ Icc u (u+T) ⊆ (fun t => o+t) ⁻¹' A := by
    rintro t ⟨hv,hl,hr⟩
    exact ⟨hv,add_le_add_right hl o,by rw [add_assoc]; exact add_le_add_right hr o⟩
  have hp := measurePreserving_add_left (volume : Measure ℝ) o
  have hm := Measure.le_map_apply (μ:=volume) hp.measurable.aemeasurable A
  rw [hp.map_eq] at hm
  have hf : volume A ≠ ⊤ := measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne
  apply le_trans _ (h s hs ε he (o+u) T ht)
  exact ENNReal.toReal_mono hf ((measure_mono hsub).trans hm)

theorem gaussian_occupation :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
        isSelfAdjoint_pathHamiltonian _⟩
      ∀ s ≤ K/(4096*(Nat.log 2 K+1)), ∀ ε ≤ (11/80:ℝ), ∀ u T : ℝ, (2:ℝ)^(390000*K) ≤ T →
        volume.real (visitSet H s ε ∩ Icc u (u+T)) ≤ 1/(2:ℝ)^(K+K/8)*T :=
  gaussian_sparse

#print axioms gaussian_occupation
#print axioms sparse.shift
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Orbit
