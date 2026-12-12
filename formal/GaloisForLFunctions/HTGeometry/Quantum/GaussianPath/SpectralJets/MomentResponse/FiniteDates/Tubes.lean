import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Capture
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.BudgetOccupation
import GaloisForLFunctions.HTGeometry.UniformFixedErrorSpectralTorusCircuitHardnessLaw

/-! # Time spent in a union of physical circuit tubes

A single scalar net handles the common projective phase. The other
coordinates are read in the actual eigenvector unitary. -/

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
open SharpOccupation
noncomputable section

variable {K : ℕ}
private abbrev Bits (K : ℕ) := Fin K → Bool

private theorem diagonal_fit (H : selfAdjoint (Register K)) (W : unitaryGroup (Bits K) ℂ)
    (c : ℂ) (t : ℝ) (h : ‖unitaryEvolution H.val t-c • W.val‖ ≤ 2/5) :
    let V := H.2.isHermitian.eigenvectorUnitary
    ∀ j, ‖turn (H.2.isHermitian.eigenvalues j) t-c*(V⁻¹*W*V).val j j‖ ≤ 2/5 := by
  intro V j
  let f (j) := turn (H.2.isHermitian.eigenvalues j) t
  let B := V⁻¹*W*V
  have hU : unitaryEvolution H.val t = V.val * diagonal f * star V.val :=
    unitaryEvolution_spectral H.2.isHermitian t
  have hBW : V.val * B.val * star V.val = W.val := by
    have he : V*B*V⁻¹=W := by unfold B; group
    exact congrArg Subtype.val he
  have hd : ‖diagonal f-c • B.val‖ ≤ 2/5 := by
    rw [←l2_opNorm_unitary_conj_eq V.2,Matrix.mul_sub,Matrix.sub_mul,←hU,
      Matrix.mul_smul,Matrix.smul_mul,hBW]
    exact h
  have hh := (norm_entry_le_l2_opNorm _ j j).trans hd
  rw [Matrix.sub_apply,diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul] at hh
  exact hh

private theorem net_fit (H : selfAdjoint (Register K)) {s : ℕ} {ε t : ℝ}
    (hε : ε ≤ 11/80) (h : t ∈ visitSet H s ε) (F : Finset ℂ)
    (hF : ∀ u : ℂ, ‖u‖ = 1 → ∃ z ∈ F, ‖u-z‖ ≤ 1/80) :
    ∃ (c : F) (W : atMostQuarterCircuitNet K s),
      ‖unitaryEvolution H.val t-c.val • W.val.val‖ ≤ 2/5 := by
  obtain ⟨z,hz,C,hC,he⟩ := h
  obtain ⟨W,hW,hn⟩ := atMostQuarterCircuitNet_cover C hC
  obtain ⟨c,hc,hclose⟩ := hF z hz
  refine ⟨⟨c,hc⟩,⟨W,hW⟩,?_⟩
  have hb : ‖z • C.eval.val-z • W.val‖ ≤ 1/4 := by
    rw [←smul_sub,norm_smul,hz,one_mul]
    simpa only [dist_eq_norm] using hn
  have hd : ‖z • W.val-c • W.val‖ ≤ 1/80 := by
    rw [←sub_smul,norm_smul,CStarRing.norm_of_mem_unitary W.2,mul_one]
    exact hclose
  apply (norm_sub_le_norm_sub_add_norm_sub _ (z • C.eval.val) _).trans
  apply le_trans (add_le_add (he.trans hε)
    ((norm_sub_le_norm_sub_add_norm_sub _ (z • W.val) _).trans (add_le_add hb hd)))
  norm_num

/-- All origins and lengths share the same spectral section. -/
theorem tube_bound (H : selfAdjoint (Register K)) {d : ℕ} (hd₀ : 3 ≤ d)
    {δ : ℝ} (hδ : 0 < δ) (h : rich d H.2.isHermitian.eigenvalues δ)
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
      (fun _ _ hn => energy_gap hd₀ hs hn) hT hprice u).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))) hT.le
  apply (measureReal_mono hsub hf).trans ((measureReal_iUnion_fintype_le A).trans _)
  apply (Finset.sum_le_sum (fun p _ => hj p)).trans
  have hp : (Fintype.card P:ℝ) ≤ (F.card:ℝ)*atMostQuarterCircuitEntropyBound K s := by
    simp only [P,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (atMostQuarterCircuitNet_card_real_le ..) (by positivity)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity)) hT.le

theorem tube_duration (H : selfAdjoint (Register K)) (hK : 3 ≤ K)
    (h : rich K H.2.isHermitian.eigenvalues (scale K^19))
    (F : Finset ℂ) (hF : ∀ u : ℂ, ‖u‖ = 1 → ∃ z ∈ F, ‖u-z‖ ≤ 1/80)
    (s : ℕ) {ε : ℝ} (hε : ε ≤ 11/80) (u T : ℝ) (ht : record K ≤ T) :
    volume.real (visitSet H s ε ∩ Set.Icc u (u+T)) ≤
      (F.card:ℝ)*atMostQuarterCircuitEntropyBound K s * (3/(3:ℝ)^(K-K/8))*T := by
  have hk : 0 < K := by omega
  exact tube_bound H hK (pow_pos (scale_pos K) 19) h F hF s hε u T
    (lt_of_lt_of_le (by unfold record; positivity) ht) (record_price hK le_rfl ht)

#print axioms tube_duration
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
