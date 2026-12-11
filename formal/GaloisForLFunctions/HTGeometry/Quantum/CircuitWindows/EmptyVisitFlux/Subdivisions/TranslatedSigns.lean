import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.SignCount

/-! # Affordable signs under a family of left translations

A fixed unitary multiplier preserves the projective separation of spectral
reflections. Each prescribed shift therefore excludes at most the same
number of signs from a simultaneous hardness test.
-/
open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
noncomputable section

private abbrev Reg (n : ℕ) := Matrix (Fin n → Bool) (Fin n → Bool) ℂ

/-- Anchored sign patterns admitting a fit after the common multiplier W. -/
def translatedAffordableSigns {n d : ℕ} (e : (Fin n → Bool) ≃ Fin (d+1))
    (V W : unitaryGroup (Fin n → Bool) ℂ) (s : ℕ) : Finset (Fin d → Bool) := by
  classical
  exact Finset.univ.filter fun x =>
    ¬ProjectiveCircuitSeparated n (11/25) s (W.val*anchoredSpectralBooleanReflection e V x)

theorem mem_translatedAffordableSigns {n d s : ℕ} (e : (Fin n → Bool) ≃ Fin (d+1))
    (V W : unitaryGroup (Fin n → Bool) ℂ) (x : Fin d → Bool) :
    x ∈ translatedAffordableSigns e V W s ↔
      ¬ProjectiveCircuitSeparated n (11/25) s (W.val*anchoredSpectralBooleanReflection e V x) := by
  classical
  simp [translatedAffordableSigns]

/-- The packing bound charges one circuit-net point per affordable sign,
even when the common multiplier has arbitrarily high gate complexity. -/
theorem translatedAffordableSigns_card_le_net {n d s : ℕ} (e : (Fin n → Bool) ≃ Fin (d+1))
    (V W : unitaryGroup (Fin n → Bool) ℂ) :
    (translatedAffordableSigns e V W s).card ≤ (atMostQuarterCircuitNet n s).card := by
  classical
  let A := translatedAffordableSigns e V W s
  let F : Finset (Reg n) := (atMostQuarterCircuitNet n s).image Subtype.val
  let p (x : Fin d → Bool) := W.val*anchoredSpectralBooleanReflection e V x
  by_contra! h
  have hcard : F.card < Fintype.card A := by
    simpa only [F,A,Finset.card_image_of_injective _ Subtype.val_injective,Fintype.card_coe] using h
  have hsep {x y : A} (hxy : x≠y) (c : ℂ) (hc : ‖c‖=1) :
      Real.sqrt 2 ≤ ‖p x.val-c • p y.val‖ := by
    dsimp only [p]
    rw [← Matrix.mul_smul,← mul_sub,CStarRing.norm_coe_unitary_mul]
    exact spectral_reflection_sqrt_two_separation e V (fun he => hxy (Subtype.ext he)) c hc
  obtain ⟨x,hfar⟩ := exists_projectively_far_from_small_net (fun y : A => p y.val)
    (Real.sqrt 2) (69/100) hsep (by rw [Real.lt_sqrt (by norm_num)]; norm_num) F hcard
  apply (mem_translatedAffordableSigns e V W x.val).mp x.property
  intro z hz C hC
  obtain ⟨Q,hQ,hmove⟩ := atMostQuarterCircuitNet_cover C hC
  have hf := hfar Q (Finset.mem_image.mpr ⟨Q,hQ,rfl⟩) z hz
  have hclose : ‖z • (C.eval : Reg n)-z • (Q : Reg n)‖ ≤ 1/4 := by
    rw [← smul_sub,norm_smul,hz,one_mul]
    simpa only [dist_eq_norm] using hmove
  change 11/25 < ‖p x.val-z • C.eval.val‖
  linarith only [hf,hclose,norm_sub_le_norm_sub_add_norm_sub
    (p x.val) (z • (C.eval : Reg n)) (z • (Q : Reg n))]

/-- At least 31D/64 bits of the anchored sign count remain after paying
for the entire near-Hilbert circuit net. -/
theorem nearHilbert_net_sign_fraction {n d : ℕ} (hn : 64 ≤ n)
    (e : (Fin n → Bool) ≃ Fin (d+1)) :
    let P := nearHilbertContinuousCircuitBudget n
    2^(31*(2^n/64))*(atMostQuarterCircuitNet n P).card ≤ 2^d := by
  intro P
  have hdim : d+1 = 2^n := by simpa using (Fintype.card_congr e).symm
  have hP : n+1 ≤ P := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0<64*(n+1))).mpr
    simpa only [sq,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using
      ReturnExcursions.dimension_dominates_speed hn
  have hpay : 64*(n+1)*P ≤ 2^n := Nat.mul_div_le ..
  have hnP : 64*(n*P)+64*P ≤ 2^n := by
    simpa only [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.mul_assoc] using hpay
  have hex : 31*(2^n/64)+(33*n*P+n+1) ≤ d := by rw [Nat.mul_assoc 33 n P]; omega
  calc
    _ ≤ 2^(31*(2^n/64))*2^(33*n*P+n+1) :=
      Nat.mul_le_mul_left _ (ReturnExcursions.full_budget_net_card hn)
    _ = 2^(31*(2^n/64)+(33*n*P+n+1)) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hex

theorem nearHilbert_translatedAffordableSigns_fraction {n d : ℕ} (hn : 64 ≤ n)
    (e : (Fin n → Bool) ≃ Fin (d+1)) (V W : unitaryGroup (Fin n → Bool) ℂ) :
    let P := nearHilbertContinuousCircuitBudget n
    2^(31*(2^n/64))*(translatedAffordableSigns e V W P).card ≤ 2^d :=
  (Nat.mul_le_mul_left _ (translatedAffordableSigns_card_le_net e V W)).trans
    (nearHilbert_net_sign_fraction hn e)

/-- The exceptional fraction for a finite set of shifts costs only its
cardinality. The shifts may be chosen after the eigenbasis. -/
theorem nearHilbert_translated_grid_fraction {n d : ℕ} {ι : Type*} (hn : 64 ≤ n)
    (e : (Fin n → Bool) ≃ Fin (d+1)) (V : unitaryGroup (Fin n → Bool) ℂ)
    (G : Finset ι) (W : ι → unitaryGroup (Fin n → Bool) ℂ) :
    let P := nearHilbertContinuousCircuitBudget n
    2^(31*(2^n/64))*(G.biUnion fun i => translatedAffordableSigns e V (W i) P).card ≤
      G.card*2^d := by
  classical
  intro P
  let a := 2^(31*(2^n/64))
  let B i := translatedAffordableSigns e V (W i) P
  calc
    _ ≤ a*(∑ i ∈ G, (B i).card) := Nat.mul_le_mul_left a Finset.card_biUnion_le
    _ = ∑ i ∈ G, a*(B i).card := Finset.mul_sum ..
    _ ≤ ∑ _i ∈ G, 2^d := Finset.sum_le_sum fun i _ =>
      nearHilbert_translatedAffordableSigns_fraction hn e V (W i)
    _ = _ := by simp

#print axioms translatedAffordableSigns_card_le_net
#print axioms nearHilbert_translated_grid_fraction
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
