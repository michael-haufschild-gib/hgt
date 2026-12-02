import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.SelmerOrderCountStatements
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.ShortNorms.RayClass.ClassNumberBound

/-! Counting ideals in the Minkowski range bounds the number of Selmer generators logarithmically in the discriminant. -/

open NumberField

namespace UpperTheory.V.ZK

theorem gens_le (L : Type) [Field L] [NumberField L] :
    (gens L : ℝ) ≤ 2 * (Module.finrank ℚ L : ℝ) +
      2 * (2 * (Module.finrank ℚ L : ℝ)) * Real.log (2 * ((discr L).natAbs : ℝ)) + 2 := by
  let n := Module.finrank ℚ L
  let d : ℝ := (discr L).natAbs
  let s := √d
  have hd : 1 ≤ d := by
    change (1 : ℝ) ≤ ((discr L).natAbs : ℝ)
    exact_mod_cast (show 1 ≤ (discr L).natAbs from Int.natAbs_pos.mpr (discr_ne_zero L))
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr hd
  have hn : 0 < n := Module.finrank_pos
  have hs' : 1 + Real.log s ≤ s := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s by linarith)
    linarith only [h]
  have hclass : (classNumber L : ℝ) ≤ s * (1 + Real.log s) ^ (n - 1) := by
    simpa only [s, d, n, Nat.cast_natAbs, Int.cast_abs] using
      GlobalTheory.classNumber_le_sqrt_discr_mul_pow_pred L
  have hpow : (classNumber L : ℝ) ≤ s ^ n := by
    refine hclass.trans ?_
    have h := pow_le_pow_left₀ (by linarith [Real.log_nonneg hs]) hs' (n - 1)
    calc s * (1 + Real.log s) ^ (n - 1) ≤ s * s ^ (n - 1) :=
          mul_le_mul_of_nonneg_left h (by linarith)
      _ = s ^ n := by rw [← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt hn)]
  have hlogS : Real.log s ≤ Real.log (2 * d) := by
    rw [show s = √d from rfl, Real.log_sqrt (by linarith : 0 ≤ d)]
    have h := Real.log_le_log (show 0 < d by linarith) (show d ≤ 2 * d by linarith)
    linarith only [h, Real.log_nonneg hd]
  have hlog : Real.log (classNumber L) ≤ n * Real.log (2 * d) := by
    have h := Real.log_le_log (Nat.cast_pos.mpr (classNumber_pos L)) hpow
    rw [Real.log_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left hlogS (Nat.cast_nonneg n))
  let g := Nat.log 2 (classNumber L)
  have hg : (g : ℝ) * Real.log 2 ≤ Real.log (classNumber L) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 (classNumber_pos L).ne'
  have hhalf : (g : ℝ) / 2 ≤ g * Real.log 2 := by
    have h₂ : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg g)]
  have hN : 0 ≤ (n : ℝ) * Real.log (2 * d) :=
    mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by linarith))
  have hfinal : (g : ℝ) ≤ 4 * n * Real.log (2 * d) := by
    linarith only [hg, hhalf, hlog, hN]
  simpa only [gens, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, n, d, g] using
    (show 2 * (n : ℝ) + g + 2 ≤ 2 * n + 2 * (2 * n) * Real.log (2 * d) + 2 by
      linarith only [hfinal])

end UpperTheory.V.ZK

#print axioms UpperTheory.V.ZK.gens_le
