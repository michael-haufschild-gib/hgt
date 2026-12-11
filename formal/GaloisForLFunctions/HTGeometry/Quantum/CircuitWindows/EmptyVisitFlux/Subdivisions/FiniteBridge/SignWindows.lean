import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.TranslatedSigns
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.HardMidpoints
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.PhysicalRadius
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.WindowGrid

/-! # Spectral signs certifying long return gaps -/

open Matrix Set
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
open SharpOccupation ReturnExcursions
noncomputable section

/-- At least half of all anchored signs certify the whole shifted window
whenever the physical midpoint is within one fifth of that sign. -/
theorem many_sign_excursion_windows {K d : ℕ} (hK : 64 ≤ K)
    (H : selfAdjoint (Register K)) (e : (Fin K → Bool) ≃ Fin (d+1))
    (V : unitaryGroup (Fin K → Bool) ℂ) {R G : ℝ} (hR : 0 ≤ R)
    (hL : R ≤ midpointWindowRadius H K) (a : ℝ)
    (hvisit : ∀ a : ℝ, ∃ t ∈ Icc a (a+G), HasProjectiveCircuitApproximation K
      (1/10) 0 (unitaryEvolution H.val t)) :
    ∃ X : Finset (Fin d → Bool), 2^d ≤ 2*X.card ∧
      2^(15*(2^K/64))*(2^d-X.card) ≤ 2^d ∧ ∀ x ∈ X, ∀ t : ℝ, ∀ z : ℂ,
      ‖z‖=1 → ‖unitaryEvolution H.val (t/2)-z • anchoredSpectralBooleanReflection e V x‖≤1/5 →
      IsExcursionWindow H (nearHilbertContinuousCircuitBudget K) (t/2+a-R) (2*R) G := by
  classical
  let m := 2^K/64
  let N := (2:ℕ)^(16*m)
  let P := nearHilbertContinuousCircuitBudget K
  let mesh := midpointGridMesh H
  let L := midpointWindowRadius H K
  let S := midpointGrid a L mesh
  let W (b : ℝ) : unitaryGroup (Fin K → Bool) ℂ :=
    ⟨unitaryEvolution H.val b,unitaryEvolution_mem_unitary H.2 b⟩
  let B := S.biUnion fun b => translatedAffordableSigns e V (W b) P
  have hm : 0 < mesh := by dsimp only [mesh,midpointGridMesh]; positivity
  have hv : ‖H.val‖*mesh ≤ 1/40 := by
    rw [show mesh = 1/(40*(1+‖H.val‖)) by rfl,mul_one_div,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only
  have hcard : S.card ≤ N := (midpointGrid_card ..).trans
    (midpointGrid_count (Nat.two_pow_pos _) hm (R := L) rfl).le
  have hdim : 64 ≤ 2^K := (show 64=(2:ℕ)^6 by decide) ▸
    Nat.pow_le_pow_right (by decide) (show 6≤K by omega)
  have hdouble : 2*N ≤ 2^(31*m) := by
    rw [show 2*N=2^(16*m+1) by rw [pow_succ]; exact Nat.mul_comm ..]
    exact Nat.pow_le_pow_right (by decide) (by dsimp only [m]; omega)
  have hprice : N*(2*B.card) ≤ N*2^d := calc
    _ = (2*N)*B.card := by ac_rfl
    _ ≤ 2^(31*m)*B.card := Nat.mul_le_mul_right _ hdouble
    _ ≤ S.card*2^d := nearHilbert_translated_grid_fraction hK e V S W
    _ ≤ _ := Nat.mul_le_mul_right _ hcard
  have hcheap := Nat.le_of_mul_le_mul_left hprice (show 0<N from Nat.two_pow_pos _)
  have hall : Fintype.card (Fin d → Bool)=2^d := by simp
  have hh : 2^d ≤ 2*Bᶜ.card := by rw [Finset.card_compl,hall]; omega
  have hstrong : N*(2^(15*m)*B.card) ≤ N*2^d := calc
    _ = 2^(31*m)*B.card := by
      rw [←Nat.mul_assoc,show N*2^(15*m) = 2^(31*m) by
        dsimp only [N]; rw [←pow_add]; congr 1; omega]
    _ ≤ S.card*2^d := nearHilbert_translated_grid_fraction hK e V S W
    _ ≤ _ := Nat.mul_le_mul_right _ hcard
  have hB := Nat.le_of_mul_le_mul_left hstrong (show 0<N from Nat.two_pow_pos _)
  have hle : B.card ≤ 2^d := by simpa only [Finset.card_univ,hall] using Finset.card_le_univ B
  refine ⟨Bᶜ,hh,?_,?_⟩
  · rwa [Finset.card_compl,hall,Nat.sub_sub_self hle]
  intro x hx t z hz hshadow
  by_contra hbad
  obtain ⟨b,hb,hfit⟩ := excursion_failure_grid H P hR hL hm hv hvisit t a hbad
  let U := unitaryEvolution H.val (t/2)
  let J := anchoredSpectralBooleanReflection e V x
  have hr : ProjectiveCircuitSeparated K (11/25) P ((W b).val*J) := by
    by_contra h
    exact (Finset.mem_compl.mp hx) (Finset.mem_biUnion.mpr
      ⟨b,hb,(mem_translatedAffordableSigns e V (W b) x).mpr h⟩)
  have hu : (W b).val*U=unitaryEvolution H.val (t/2+b) := by
    have h := unitaryEvolution_sub_mul H (b+t/2) (t/2)
    rw [add_sub_cancel_right,add_comm b] at h
    exact h
  have hclose : ‖unitaryEvolution H.val (t/2+b)-z • ((W b).val*J)‖≤1/5 := by
    rw [←hu,←Matrix.mul_smul,←mul_sub,CStarRing.norm_coe_unitary_mul]
    exact hshadow
  exact hard_of_sign_shadow _ _ hz hclose hr _ (by norm_num) hfit

#print axioms many_sign_excursion_windows
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
