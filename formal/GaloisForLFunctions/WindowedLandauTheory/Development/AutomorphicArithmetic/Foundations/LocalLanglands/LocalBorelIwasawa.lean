import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalIntegralMatrices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group

/-! Iwasawa decomposition over a valued field. Integral column operations
eliminate entries below the diagonal from the last row upwards. -/

noncomputable section

open Matrix ValuativeRel
open scoped Classical ValuativeRel

namespace GlobalTheory.GLp

variable (K : Type) [Field K] [ValuativeRel K]

private lemma mul_column_operation_apply {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (r : Fin n)
    (c : Fin n → R) (x b : Fin n) :
    (M * Matrix.of fun a b => (if a = b then (1 : R) else 0) + (if a = r ∧ b ≠ r then c b else 0)) x b =
      M x b + (if b ≠ r then M x r * c b else 0) := by
  by_cases hb : b = r
  · subst hb
    simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply, hb, mul_add, Finset.sum_add_distrib]

private lemma column_operation_mul_neg_eq_one {R : Type*} [CommRing R] {n : ℕ} (r : Fin n) (c : Fin n → R) :
    (Matrix.of fun a b => (if a = b then (1 : R) else 0) + (if a = r ∧ b ≠ r then c b else 0)) *
      (Matrix.of fun a b => (if a = b then (1 : R) else 0) + (if a = r ∧ b ≠ r then -c b else 0)) = 1 := by
  ext a b
  rw [mul_column_operation_apply _ r (fun b => -c b)]
  by_cases hbr : b = r
  · subst hbr
    simp [Matrix.one_apply]
  · by_cases har : a = r
    · subst har
      have hne : a ≠ b := fun h => hbr h.symm
      simp [Matrix.one_apply, hbr, hne]
    · simp [Matrix.one_apply, hbr, har]

private lemma exists_localIntegralGL_eq_column_operation {n : ℕ} (r : Fin n) (c : Fin n → K)
    (hc : ∀ b, c b ∈ 𝒪[K]) :
    ∃ k ∈ localIntegralGL (n := Fin n) K, (k : Matrix (Fin n) (Fin n) (K)) =
      Matrix.of fun a b => (if a = b then (1 : K) else 0) +
        (if a = r ∧ b ≠ r then c b else 0) := by
  classical
  let A : Matrix (Fin n) (Fin n) K := Matrix.of fun a b =>
    (if a = b then 1 else 0) + (if a = r ∧ b ≠ r then c b else 0)
  let B : Matrix (Fin n) (Fin n) K := Matrix.of fun a b =>
    (if a = b then 1 else 0) + (if a = r ∧ b ≠ r then -c b else 0)
  have hAB : A * B = 1 := column_operation_mul_neg_eq_one r c
  have hBA : B * A = 1 := by simpa [A, B] using column_operation_mul_neg_eq_one r (-c)
  let u : GL (Fin n) K := ⟨A, B, hAB, hBA⟩
  refine ⟨u, ⟨?_, ?_⟩, rfl⟩
  · intro i j
    change A i j ∈ 𝒪[K]
    simp only [A, Matrix.of_apply]
    refine Subring.add_mem _ ?_ ?_
    · split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _
    · split_ifs
      · exact hc j
      · exact Subring.zero_mem _
  · intro i j
    change B i j ∈ 𝒪[K]
    simp only [B, Matrix.of_apply]
    refine Subring.add_mem _ ?_ ?_
    · split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _
    · split_ifs
      · exact Subring.neg_mem _ (hc j)
      · exact Subring.zero_mem _
private lemma exists_integral_mul_clears_below_diag_from {n : ℕ} (M : Matrix (Fin n) (Fin n) (K)) (i0 : Fin n)
    (hM : ∀ i j : Fin n, i0 < i → j < i → M i j = 0) :
    ∃ k ∈ localIntegralGL (n := Fin n) K, ∀ i j : Fin n, i0 ≤ i → j < i →
      (M * (k : Matrix (Fin n) (Fin n) (K))) i j = 0 := by
  classical
  by_cases hz : ∀ j, j < i0 → M i0 j = 0
  · refine ⟨1, Subgroup.one_mem _, fun i j hi hj => ?_⟩
    simp only [Units.val_one, Matrix.mul_one]
    rcases hi.lt_or_eq with h | h
    · exact hM i j h hj
    · subst h
      exact hz j hj
  push_neg at hz
  obtain ⟨j1, hj1, hj1ne⟩ := hz
  obtain ⟨p, hpS, hpmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun j => j ≤ i0))
    (fun j => (valuation K) (M i0 j)) ⟨i0, by simp⟩
  have hp : p ≤ i0 := (Finset.mem_filter.mp hpS).2
  have hmax : ∀ j, j ≤ i0 → (valuation K) (M i0 j) ≤ (valuation K) (M i0 p) := fun j hj => hpmax j (by simp [hj])
  have hppos : 0 < (valuation K) (M i0 p) :=
    lt_of_lt_of_le ((Valuation.pos_iff _).mpr hj1ne) (hmax j1 hj1.le)
  obtain ⟨k1, hk1, hrows1, hpiv1, hne1⟩ : ∃ k1 ∈ localIntegralGL (n := Fin n) K,
      (∀ i j : Fin n, i0 < i → j < i →
        (M * (k1 : Matrix (Fin n) (Fin n) (K))) i j = 0) ∧
      (∀ j, j ≤ i0 → (valuation K) ((M * (k1 : Matrix (Fin n) (Fin n) (K))) i0 j) ≤
        (valuation K) ((M * (k1 : Matrix (Fin n) (Fin n) (K))) i0 i0)) ∧
      (M * (k1 : Matrix (Fin n) (Fin n) (K))) i0 i0 ≠ 0 := by
    by_cases heq : (valuation K) (M i0 i0) = (valuation K) (M i0 p)
    · refine ⟨1, Subgroup.one_mem _, ?_, ?_, ?_⟩
      · simpa using hM
      · intro j hj
        simpa [heq] using hmax j hj
      · simp only [Units.val_one, Matrix.mul_one]
        intro h0
        rw [h0, map_zero] at heq
        exact (ne_of_lt hppos) heq
    · have hlt : (valuation K) (M i0 i0) < (valuation K) (M i0 p) := lt_of_le_of_ne (hmax i0 le_rfl) heq
      have hpi0 : p ≠ i0 := fun h => heq (by rw [h])
      obtain ⟨k1, hk1, hk1eq⟩ := exists_localIntegralGL_eq_column_operation K p (fun b => if b = i0 then 1 else 0) (fun b => by
        split_ifs
        · exact Subring.one_mem _
        · exact Subring.zero_mem _)
      have hdiag : (M * (k1 : Matrix (Fin n) (Fin n) (K))) i0 i0 = M i0 i0 + M i0 p := by
        rw [hk1eq, mul_column_operation_apply]
        simp [Ne.symm hpi0]
      refine ⟨k1, hk1, ?_, ?_, ?_⟩
      · intro i j hi hj
        rw [hk1eq, mul_column_operation_apply, hM i j hi hj, hM i p hi (lt_of_le_of_lt hp hi)]
        simp
      · intro j hj
        rw [hdiag, Valuation.map_add_eq_of_lt_right _ hlt]
        by_cases hji : j = i0
        · subst hji
          rw [hdiag, Valuation.map_add_eq_of_lt_right _ hlt]
        · rw [hk1eq, mul_column_operation_apply]
          simp only [hji, if_false, mul_zero, ite_self, add_zero]
          exact hmax j hj
      · rw [hdiag]
        intro h0
        have h1 := Valuation.map_add_eq_of_lt_right (valuation K) hlt
        rw [h0, map_zero] at h1
        exact (ne_of_lt hppos) h1
  set M1 := M * (k1 : Matrix (Fin n) (Fin n) (K)) with hM1
  obtain ⟨k2, hk2, hk2eq⟩ := exists_localIntegralGL_eq_column_operation K i0
    (fun b => if b < i0 then -(M1 i0 b / M1 i0 i0) else 0) (fun b => by
      split_ifs with hb
      · change valuation K _ ≤ 1
        rw [Valuation.map_neg, map_div₀]
        exact div_le_one_of_le₀ (hpiv1 b hb.le) zero_le
      · exact Subring.zero_mem _)
  refine ⟨k1 * k2, Subgroup.mul_mem _ hk1 hk2, fun i j hi hj => ?_⟩
  rw [Units.val_mul, ← Matrix.mul_assoc, ← hM1, hk2eq, mul_column_operation_apply]
  rcases hi.lt_or_eq with h | h
  · rw [hrows1 i j h hj, hrows1 i i0 h h]
    simp
  · subst h
    have hji : j ≠ i0 := ne_of_lt hj
    simp only [hji, ne_eq, not_false_eq_true, if_true, hj]
    field_simp
    ring

theorem exists_localBorelIwasawa {n : ℕ} (g : GL (Fin n) (K)) :
    ∃ b k : GL (Fin n) (K),
      (b : Matrix (Fin n) (Fin n) (K)).BlockTriangular id ∧
      k ∈ localIntegralGL K ∧ g = b * k := by
  classical
  have key : ∀ r, r ≤ n → ∃ k ∈ localIntegralGL (n := Fin n) K, ∀ i j : Fin n, n - r ≤ i.val → j < i →
      ((g : Matrix (Fin n) (Fin n) (K)) *
        (k : Matrix (Fin n) (Fin n) (K))) i j = 0 := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨1, Subgroup.one_mem _, fun i j hi _ => ?_⟩
      have := i.isLt
      omega
    | succ r ih =>
      intro hr
      obtain ⟨k, hk, hup⟩ := ih (by omega)
      obtain ⟨k2, hk2, h2⟩ := exists_integral_mul_clears_below_diag_from K
        ((g : Matrix (Fin n) (Fin n) (K)) * (k : Matrix (Fin n) (Fin n) (K)))
        ⟨n - r - 1, by omega⟩ (fun i j hi hj => hup i j (by rw [Fin.lt_def] at hi; simp at hi; omega) hj)
      refine ⟨k * k2, Subgroup.mul_mem _ hk hk2, fun i j hi hj => ?_⟩
      rw [Units.val_mul, ← Matrix.mul_assoc]
      exact h2 i j (by rw [Fin.le_def]; simp; omega) hj
  obtain ⟨k, hk, hup⟩ := key n le_rfl
  refine ⟨g * k, k⁻¹, ?_, Subgroup.inv_mem _ hk, by group⟩
  intro i j hji
  rw [Units.val_mul]
  exact hup i j (by omega) hji

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.exists_localBorelIwasawa
