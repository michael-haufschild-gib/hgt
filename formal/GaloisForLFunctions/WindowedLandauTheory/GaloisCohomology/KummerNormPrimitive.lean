import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.CyclicNormPrefixProducts
import Mathlib.Data.ZMod.Basic

/-! An explicit cochain trivializes the cup product of a Kummer character with the corresponding cyclic norm character. -/

namespace GlobalTheory.CompanionTheory.KummerNorm

open scoped BigOperators

variable {D U : Type*} [Group D] [CommGroup U] [MulDistribMulAction D U]

private theorem smul_prefix (σ g : D) (v : U) (a b : ℕ)
    (h : ∀ i, g • ((σ ^ i) • v) = (σ ^ a) • ((σ ^ i) • v)) :
    g • normPrefix σ v b = (σ ^ a) • normPrefix σ v b := by
  simp only [normPrefix, Finset.smul_prod', h]

private theorem prefix_period (σ : D) (v t : U) (N : ℕ)
    (ht : t ^ N = normPrefix σ v N) (hσ : (σ ^ N) • v = v) (a : ℕ) :
    t ^ (a % N) / normPrefix σ v (a % N) = t ^ a / normPrefix σ v a := by
  have hshift (j : ℕ) : (σ ^ N) • ((σ ^ j) • v) = (σ ^ j) • v := by
    rw [← mul_smul, ← pow_add, Nat.add_comm, pow_add, mul_smul, hσ]
  have hper (j : ℕ) : t ^ (j + N) / normPrefix σ v (j + N) = t ^ j / normPrefix σ v j := by
    rw [Nat.add_comm j N, pow_add, prefix_add, ht]
    have h : (σ ^ N) • normPrefix σ v j = normPrefix σ v j := by
      simpa only [pow_zero, one_smul] using smul_prefix σ (σ ^ N) v 0 j (fun i => by simpa using hshift i)
    rw [h, mul_div_mul_left_eq_div]
  have hiter (j b : ℕ) : t ^ (j + N * b) / normPrefix σ v (j + N * b) = t ^ j / normPrefix σ v j := by
    induction b with
    | zero => simp
    | succ b ih => rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]
  exact (hiter (a % N) (a / N)).symm.trans
    (congrArg (fun j => t ^ j / normPrefix σ v j) (Nat.mod_add_div a N))

/-- The cyclic norm's primitive with values in the \(N\)-torsion. -/
def normPrimitive {N : ℕ} (σ : D) (v t B : U) (χ : D → ZMod N) (g : D) : U :=
  (t ^ (χ g).val / normPrefix σ v (χ g).val) / (g • B / B)

/-- Dividing the prefix quotient by a coboundary gives an \(N\)-torsion cochain. Its
coboundary is the Kummer cocycle of \(t\) paired with the cyclic character. -/
theorem normPrimitive_properties {N : ℕ} [NeZero N]
    (σ : D) (v t B : U) (χ : D → ZMod N) (hχ : ∀ g h, χ (g * h) = χ g + χ h)
    (ht : t ^ N = normPrefix σ v N) (hu : ∀ g : D, g • t ^ N = t ^ N)
    (hσ : (σ ^ N) • v = v)
    (hv : ∀ g i, g • ((σ ^ i) • v) = (σ ^ (χ g).val) • ((σ ^ i) • v))
    (hB : B ^ N = ∏ i ∈ Finset.range N, normPrefix σ v i)
    (hactB : ∀ g, g • B ^ N = (σ ^ (χ g).val) • B ^ N) :
    (∀ g, normPrimitive σ v t B χ g ^ N = 1) ∧
      ∀ g h, (g • normPrimitive σ v t B χ h) * normPrimitive σ v t B χ g /
          normPrimitive σ v t B χ (g * h) = (g • t / t) ^ (χ h).val := by
  let q : D → U := fun g => t ^ (χ g).val / normPrefix σ v (χ g).val
  have hquotientPow (g : D) : q g ^ N = g • B ^ N / B ^ N := by
    have h := smul_prefix_product_pow σ v (t ^ N) N ht.symm hu (χ g).val
    change ((σ ^ (χ g).val) • (∏ i ∈ Finset.range N, normPrefix σ v i)) *
      normPrefix σ v (χ g).val ^ N = (∏ i ∈ Finset.range N, normPrefix σ v i) *
        (t ^ N) ^ (χ g).val at h
    rw [← hB, ← hactB] at h
    dsimp only [q]
    rw [div_pow, ← pow_mul, Nat.mul_comm (χ g).val N, pow_mul]
    apply (div_eq_div_iff_mul_eq_mul).2
    rw [mul_comm]
    exact h.symm
  have hquotient (g h : D) : (g • q h) * q g / q (g * h) = (g • t / t) ^ (χ h).val := by
    have hh : q (g * h) = t ^ ((χ g).val + (χ h).val) /
        normPrefix σ v ((χ g).val + (χ h).val) := by
      dsimp only [q]
      rw [hχ, ZMod.val_add]
      exact prefix_period σ v t N ht hσ _
    rw [hh]
    dsimp only [q]
    rw [smul_div', smul_pow', smul_prefix σ g v (χ g).val (χ h).val (hv g),
      prefix_add, pow_add, div_pow]
    apply Additive.ofMul.injective
    simp only [ofMul_div, ofMul_mul]
    abel
  constructor
  · intro g
    change (q g / (g • B / B)) ^ N = 1
    rw [div_pow, hquotientPow, div_pow, ← smul_pow', div_self']
  · intro g h
    change (g • (q h / (h • B / B))) * (q g / (g • B / B)) /
      (q (g * h) / ((g * h) • B / B)) = _
    rw [← hquotient g h]
    simp only [q, smul_div', mul_smul]
    apply Additive.ofMul.injective
    simp only [ofMul_div, ofMul_mul]
    abel

end GlobalTheory.CompanionTheory.KummerNorm

#print axioms GlobalTheory.CompanionTheory.KummerNorm.normPrimitive_properties
