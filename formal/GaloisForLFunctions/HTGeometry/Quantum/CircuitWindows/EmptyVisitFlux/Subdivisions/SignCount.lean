import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.RobustReflection
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.Entropy

/-! # Counting affordable square roots of a scalar spectral target

Fix the sign of one eigenvector. No quarter-net point can cover two
distinct sign reflections to projective error 11/25. At the near-Hilbert
budget the resulting fraction is at most 2^(-31D/64), where D = 2^K.
-/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
noncomputable section

private abbrev Reg (n : ℕ) := Matrix (Fin n → Bool) (Fin n → Bool) ℂ

/-- Anchored signs admitting a phased circuit fit at error 11/25. -/
def affordableSigns {n d : ℕ} (e : (Fin n → Bool) ≃ Fin (d+1))
    (V : unitaryGroup (Fin n → Bool) ℂ) (s : ℕ) : Finset (Fin d → Bool) := by
  classical
  exact Finset.univ.filter fun x =>
    ¬ProjectiveCircuitSeparated n (11/25) s (anchoredSpectralBooleanReflection e V x)

theorem mem_affordableSigns {n d s : ℕ} (e : (Fin n → Bool) ≃ Fin (d+1))
    (V : unitaryGroup (Fin n → Bool) ℂ) (x : Fin d → Bool) :
    x ∈ affordableSigns e V s ↔
      ¬ProjectiveCircuitSeparated n (11/25) s (anchoredSpectralBooleanReflection e V x) := by
  classical
  simp [affordableSigns]

/-- Restricting projective packing to the affordable signs counts every
short-circuit fit, allowing a separate circuit and global phase per sign. -/
theorem affordableSigns_card_le_net {n d s : ℕ} (e : (Fin n → Bool) ≃ Fin (d+1))
    (V : unitaryGroup (Fin n → Bool) ℂ) :
    (affordableSigns e V s).card ≤ (atMostQuarterCircuitNet n s).card := by
  classical
  let A := affordableSigns e V s
  let F : Finset (Reg n) := (atMostQuarterCircuitNet n s).image Subtype.val
  by_contra! h
  have hcard : F.card < Fintype.card A := by
    simpa only [F,A,Finset.card_image_of_injective _ Subtype.val_injective,Fintype.card_coe] using h
  obtain ⟨x,hfar⟩ := exists_projectively_far_from_small_net
    (fun y : A => anchoredSpectralBooleanReflection e V y.val) (Real.sqrt 2) (69/100)
    (fun hxy z hz => spectral_reflection_sqrt_two_separation e V
      (fun he => hxy (Subtype.ext he)) z hz)
    (by rw [Real.lt_sqrt (by norm_num)]; norm_num) F hcard
  apply (mem_affordableSigns e V x.val).mp x.property
  intro z hz C hC
  obtain ⟨W,hW,hmove⟩ := atMostQuarterCircuitNet_cover C hC
  have hf := hfar W (Finset.mem_image.mpr ⟨W,hW,rfl⟩) z hz
  have hclose : ‖z • (C.eval : Reg n)-z • (W : Reg n)‖ ≤ 1/4 := by
    rw [← smul_sub,norm_smul,hz,one_mul]
    simpa only [dist_eq_norm] using hmove
  linarith only [hf,hclose,norm_sub_le_norm_sub_add_norm_sub
    (anchoredSpectralBooleanReflection e V x.val) (z • (C.eval : Reg n)) (z • (W : Reg n))]

/-- Clearing the denominator 2^d gives the exceptional fraction at the
near-Hilbert budget. The bound is uniform in the spectral basis. -/
theorem nearHilbert_affordableSigns_fraction {n d : ℕ} (hn : 64 ≤ n)
    (e : (Fin n → Bool) ≃ Fin (d+1)) (V : unitaryGroup (Fin n → Bool) ℂ) :
    let P := nearHilbertContinuousCircuitBudget n
    2^(31*(2^n/64))*(affordableSigns e V P).card ≤ 2^d := by
  intro P
  have hdim : d+1 = 2^n := by simpa using (Fintype.card_congr e).symm
  have hP : n+1 ≤ P := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0<64*(n+1))).mpr
    simpa only [sq, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
      ReturnExcursions.dimension_dominates_speed hn
  have hpay : 64*(n+1)*P ≤ 2^n := Nat.mul_div_le ..
  have hnP : 64*(n*P)+64*P ≤ 2^n := by
    simpa only [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_assoc] using hpay
  have hex : 31*(2^n/64)+(33*n*P+n+1) ≤ d := by
    rw [Nat.mul_assoc 33 n P]
    omega
  calc
    _ ≤ 2^(31*(2^n/64))*2^(33*n*P+n+1) :=
      Nat.mul_le_mul_left _ ((affordableSigns_card_le_net e V).trans (ReturnExcursions.full_budget_net_card hn))
    _ = 2^(31*(2^n/64)+(33*n*P+n+1)) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hex

#print axioms affordableSigns_card_le_net
#print axioms nearHilbert_affordableSigns_fraction
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
