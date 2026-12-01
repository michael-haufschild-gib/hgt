import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Abel

/-! The prefix products of a cyclic norm supply a multiplicative primitive for the Kummer cup product. -/

namespace GlobalTheory.CompanionTheory.KummerNorm

open scoped BigOperators

section CyclicProducts

variable {D U : Type*} [Group D] [CommGroup U] [MulDistribMulAction D U]

/-- The first \(a\) factors of the cyclic norm of \(v\). -/
def normPrefix (σ : D) (v : U) (a : ℕ) : U :=
  ∏ i ∈ Finset.range a, (σ ^ i) • v

@[simp] theorem prefix_zero (σ : D) (v : U) : normPrefix σ v 0 = 1 := by
  simp [normPrefix]

theorem prefix_succ (σ : D) (v : U) (a : ℕ) :
    normPrefix σ v (a + 1) = normPrefix σ v a * ((σ ^ a) • v) := by
  rw [normPrefix, Finset.prod_range_succ]
  rfl

theorem prefix_add (σ : D) (v : U) (a b : ℕ) :
    normPrefix σ v (a + b) = normPrefix σ v a * ((σ ^ a) • normPrefix σ v b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, prefix_succ, ih, prefix_succ, smul_mul', pow_add, mul_smul, mul_assoc]

private theorem prefix_shift (σ : D) (v : U) (a : ℕ) :
    (σ • normPrefix σ v a) * v = normPrefix σ v (a + 1) := by
  rw [Nat.add_comm a 1, prefix_add, prefix_succ, prefix_zero, pow_zero, one_smul, one_mul, pow_one, mul_comm]

/-- Multiplying all proper prefix products cancels their cyclic shifts against the full norm. -/
theorem smul_prefix_product (σ : D) (v : U) (N : ℕ) :
    (σ • (∏ i ∈ Finset.range N, normPrefix σ v i)) * v ^ N =
      (∏ i ∈ Finset.range N, normPrefix σ v i) * normPrefix σ v N := by
  let b := ∏ i ∈ Finset.range N, normPrefix σ v i
  change σ • b * v ^ N = b * normPrefix σ v N
  have hshift : ∏ i ∈ Finset.range N, normPrefix σ v (i + 1) =
      ∏ i ∈ Finset.range (N + 1), normPrefix σ v i := by
    rw [Finset.prod_range_succ']
    simp only [prefix_zero, mul_one]
  calc
    σ • b * v ^ N = ∏ i ∈ Finset.range N, (σ • normPrefix σ v i) * v := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [Finset.smul_prod']
    _ = ∏ i ∈ Finset.range (N + 1), normPrefix σ v i := by
      simp only [prefix_shift, hshift]
    _ = b * normPrefix σ v N := Finset.prod_range_succ _ _

/-- The full cyclic norm makes the \(N\)-th power of every prefix quotient a coboundary. -/
theorem smul_prefix_product_pow (σ : D) (v u : U) (N : ℕ)
    (hu : normPrefix σ v N = u) (hfix : ∀ g : D, g • u = u) (a : ℕ) :
    let b := ∏ i ∈ Finset.range N, normPrefix σ v i
    ((σ ^ a) • b) * normPrefix σ v a ^ N = b * u ^ a := by
  let b := ∏ i ∈ Finset.range N, normPrefix σ v i
  change ((σ ^ a) • b) * normPrefix σ v a ^ N = b * u ^ a
  have hb : (σ • b) * v ^ N = b * u := by
    rw [← hu]
    exact smul_prefix_product σ v N
  induction a with
  | zero => simp
  | succ a ih =>
    calc
      _ = (((σ ^ a) • (σ • b)) * ((σ ^ a) • v) ^ N) * normPrefix σ v a ^ N := by
        rw [pow_succ, mul_smul, prefix_succ, mul_pow]
        ac_rfl
      _ = ((σ ^ a) • (σ • b * v ^ N)) * normPrefix σ v a ^ N := by
        rw [smul_mul', smul_pow']
      _ = b * u ^ (a + 1) := by
        rw [hb, smul_mul', hfix, mul_right_comm, ih, pow_succ, mul_assoc]

end CyclicProducts

end GlobalTheory.CompanionTheory.KummerNorm

#print axioms GlobalTheory.CompanionTheory.KummerNorm.smul_prefix_product_pow
