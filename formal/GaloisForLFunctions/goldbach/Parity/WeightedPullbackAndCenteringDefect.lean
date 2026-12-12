import GaloisForLFunctions.RHTower.FieldOneFiniteCyclicFourierParseval
import Mathlib.Analysis.Real.Sqrt

/-!
# Weighted Pullback Multiplicity Norm Law, Zero-Mode Fourier Invariance, and Pre-Cauchy Centering

This module establishes two exact finite-dimensional harmonic and bilinear laws governing
signed-affine dispersion operators:

1. **Weighted pullback multiplicity norm law and cyclic DFT invariance:**
   For finite index types `I, J`, coordinate map `π : I → J`, and weights `w : I → ℂ`, the
   weighted pullback `(weightedPullback π w g) i = w i * g (π i)` has exact squared `ℓ² → ℓ²`
   operator norm `max_a ∑_{π i = a} ‖w i‖² ≥ (∑_i ‖w i‖²) / |J|`. Because the normalized cyclic
   discrete Fourier transform `normCyclicDFT` on `ZMod q` is a bijective `ℓ²`-isometry, composing
   with `normCyclicDFT` preserves this exact norm identically (attained on dual plane waves). Even
   after inserting zero-mode removal `zeroModeRemove` (`f 0 = 0`, `q ≥ 2`), the single unit impulse
   `δ₁` achieves `(∑_i ‖w i‖²) / q` identically, and the zero-mode-projected dual plane wave of a
   maximizing fibre retains at least `(q - 1) / q` of the full worst-fibre multiplicity norm.

2. **Pre-Cauchy projection Pythagoras law and empirical-vs-model discrepancy splitting:**
   For any `ℓ²`-self-adjoint idempotent `P` on `I → ℂ` and any model `M` whose columns lie in the
   range of `P` (`∀ β, P (M β) = M β`), the empirical residual `F β - P (F β)` and the
   empirical-to-model discrepancy `P (F β) - M β` are strictly orthogonal:
   `‖F β - M β‖₂² = ‖F β - P (F β)‖₂² + ‖P (F β) - M β‖₂²`,
   and the centered bilinear form splits into
   `⟪α, F β⟫ - ⟪α, M β⟫ = ⟪α - P α, F β - P (F β)⟫ + ⟪P α, P (F β) - M β⟫`.
   When `P α = 0`, both the model main term and the discrepancy term vanish identically.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
set_option autoImplicit false

/-! ## Part I: Finite `ℓ²` inner product, Cauchy–Schwarz, and weighted pullback norm law -/

/-- Standard sesquilinear `ℓ²` inner product `∑ i, conj (u i) * v i` on a finite index type. -/
def finiteL2Inner {I : Type*} [Fintype I] (u v : I → ℂ) : ℂ :=
  ∑ i : I, conj (u i) * v i

/-- Squared `ℓ²` norm `∑ i, ‖u i‖ ^ 2` on a finite index type. -/
def finiteL2NormSq {I : Type*} [Fintype I] (u : I → ℂ) : ℝ :=
  ∑ i : I, ‖u i‖ ^ 2

theorem finiteL2NormSq_nonneg {I : Type*} [Fintype I] (u : I → ℂ) :
    0 ≤ finiteL2NormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem finiteL2Inner_self {I : Type*} [Fintype I] (u : I → ℂ) :
    finiteL2Inner u u = ((finiteL2NormSq u : ℝ) : ℂ) := by
  simp only [finiteL2Inner, finiteL2NormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem finiteL2Inner_conj_symm {I : Type*} [Fintype I] (u v : I → ℂ) :
    conj (finiteL2Inner u v) = finiteL2Inner v u := by
  simp only [finiteL2Inner, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem finiteL2Inner_add_left {I : Type*} [Fintype I] (u₁ u₂ v : I → ℂ) :
    finiteL2Inner (u₁ + u₂) v = finiteL2Inner u₁ v + finiteL2Inner u₂ v := by
  simp only [finiteL2Inner, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem finiteL2Inner_add_right {I : Type*} [Fintype I] (u v₁ v₂ : I → ℂ) :
    finiteL2Inner u (v₁ + v₂) = finiteL2Inner u v₁ + finiteL2Inner u v₂ := by
  simp only [finiteL2Inner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem finiteL2Inner_sub_left {I : Type*} [Fintype I] (u₁ u₂ v : I → ℂ) :
    finiteL2Inner (u₁ - u₂) v = finiteL2Inner u₁ v - finiteL2Inner u₂ v := by
  simp only [finiteL2Inner, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem finiteL2Inner_sub_right {I : Type*} [Fintype I] (u v₁ v₂ : I → ℂ) :
    finiteL2Inner u (v₁ - v₂) = finiteL2Inner u v₁ - finiteL2Inner u v₂ := by
  simp only [finiteL2Inner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Orthogonal Pythagoras law for `finiteL2NormSq`. -/
theorem finiteL2NormSq_add_of_inner_eq_zero {I : Type*} [Fintype I] {u v : I → ℂ}
    (horth : finiteL2Inner u v = 0) :
    finiteL2NormSq (u + v) = finiteL2NormSq u + finiteL2NormSq v := by
  have horth' : finiteL2Inner v u = 0 := by
    rw [← finiteL2Inner_conj_symm, horth, map_zero]
  have h := finiteL2Inner_self (u + v)
  rw [finiteL2Inner_add_left, finiteL2Inner_add_right, finiteL2Inner_add_right,
    horth, horth', add_zero, zero_add, finiteL2Inner_self, finiteL2Inner_self,
    ← Complex.ofReal_add] at h
  exact Complex.ofReal_injective h.symm

/-- Finite complex Cauchy–Schwarz inequality `‖⟪u, v⟫‖² ≤ ‖u‖₂² * ‖v‖₂²`. -/
theorem norm_finiteL2Inner_sq_le {I : Type*} [Fintype I] (u v : I → ℂ) :
    ‖finiteL2Inner u v‖ ^ 2 ≤ finiteL2NormSq u * finiteL2NormSq v := by
  have h1 : ‖finiteL2Inner u v‖ ≤ ∑ i : I, ‖u i‖ * ‖v i‖ := by
    refine (norm_sum_le Finset.univ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_mul, RCLike.norm_conj]
  have h2 : (∑ i : I, ‖u i‖ * ‖v i‖) ^ 2 ≤ finiteL2NormSq u * finiteL2NormSq v :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

theorem norm_finiteL2Inner_le {I : Type*} [Fintype I] (u v : I → ℂ) :
    ‖finiteL2Inner u v‖ ≤ Real.sqrt (finiteL2NormSq u) * Real.sqrt (finiteL2NormSq v) := by
  rw [← Real.sqrt_mul (finiteL2NormSq_nonneg u), ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (norm_finiteL2Inner_sq_le u v)

/-- Coordinate unit indicator `δ_a` on a type with decidable equality. -/
def unitIndicator {J : Type*} [DecidableEq J] (a : J) : J → ℂ :=
  fun b => if b = a then 1 else 0

@[simp]
theorem finiteL2NormSq_unitIndicator {J : Type*} [Fintype J] [DecidableEq J] (a : J) :
    finiteL2NormSq (unitIndicator a) = 1 := by
  rw [finiteL2NormSq, Finset.sum_eq_single a]
  · simp [unitIndicator]
  · intro b _ hba
    simp [unitIndicator, hba]
  · intro hnot
    exact absurd (Finset.mem_univ a) hnot

/-- Weighted pullback `(T_{π, w} g)(i) = w(i) * g(π(i))`. -/
def weightedPullback {I J : Type*} (π : I → J) (w : I → ℂ) (g : J → ℂ) : I → ℂ :=
  fun i => w i * g (π i)

/-- Squared weight `∑_{π(i) = a} ‖w(i)‖²` on the fibre of `π` over `a`. -/
def fibreWeight {I J : Type*} [Fintype I] [DecidableEq J] (π : I → J) (w : I → ℂ) (a : J) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => π i = a), ‖w i‖ ^ 2

theorem fibreWeight_nonneg {I J : Type*} [Fintype I] [DecidableEq J]
    (π : I → J) (w : I → ℂ) (a : J) :
    0 ≤ fibreWeight π w a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sum_fibreWeight_eq_normSq {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (π : I → J) (w : I → ℂ) :
    (∑ a : J, fibreWeight π w a) = finiteL2NormSq w :=
  Finset.sum_fiberwise Finset.univ π (fun i => ‖w i‖ ^ 2)

/-- Maximum fibre weight `max_{a ∈ J} ∑_{π(i) = a} ‖w(i)‖²`. -/
def maxFibreWeight {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] [Nonempty J]
    (π : I → J) (w : I → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fibreWeight π w)

theorem fibreWeight_le_maxFibreWeight {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    [Nonempty J] (π : I → J) (w : I → ℂ) (a : J) :
    fibreWeight π w a ≤ maxFibreWeight π w :=
  Finset.le_sup' (fibreWeight π w) (Finset.mem_univ a)

/-- Exact fibre-wise `ℓ²` identity `‖T_{π, w} g‖₂² = ∑_a μ_{π, w}(a) ‖g(a)‖²`. -/
theorem weightedPullback_normSq_eq_sum_fibreWeight {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] (π : I → J) (w : I → ℂ) (g : J → ℂ) :
    finiteL2NormSq (weightedPullback π w g) =
      ∑ a : J, fibreWeight π w a * ‖g a‖ ^ 2 := by
  simp only [finiteL2NormSq, weightedPullback, norm_mul, mul_pow]
  rw [← Finset.sum_fiberwise Finset.univ π (fun i => ‖w i‖ ^ 2 * ‖g (π i)‖ ^ 2)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [fibreWeight, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

/-- Exact upper bound `‖T_{π, w} g‖₂² ≤ maxFibreWeight π w * ‖g‖₂²`. -/
theorem weightedPullback_normSq_le_maxFibreWeight {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] [Nonempty J] (π : I → J) (w : I → ℂ) (g : J → ℂ) :
    finiteL2NormSq (weightedPullback π w g) ≤ maxFibreWeight π w * finiteL2NormSq g := by
  rw [weightedPullback_normSq_eq_sum_fibreWeight, finiteL2NormSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  exact mul_le_mul_of_nonneg_right (fibreWeight_le_maxFibreWeight π w a) (sq_nonneg _)

/-- Attainment of `maxFibreWeight π w` on a unit coordinate indicator `δ_{a_*}`. -/
theorem exists_indicator_weightedPullback_normSq_eq_maxFibreWeight {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J] [Nonempty J] (π : I → J) (w : I → ℂ) :
    ∃ a₀ : J, finiteL2NormSq (unitIndicator a₀) = 1 ∧
      finiteL2NormSq (weightedPullback π w (unitIndicator a₀)) = maxFibreWeight π w := by
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fibreWeight π w)
  refine ⟨a₀, finiteL2NormSq_unitIndicator a₀, ?_⟩
  rw [weightedPullback_normSq_eq_sum_fibreWeight, Finset.sum_eq_single a₀]
  · simp only [unitIndicator, ↓reduceIte, norm_one, one_pow, mul_one]
    exact ha₀.symm
  · intro b _ hba
    simp [unitIndicator, hba]
  · intro hnot
    exact absurd (Finset.mem_univ a₀) hnot

/-- Pigeonhole lower bound `maxFibreWeight π w ≥ (∑_i ‖w i‖²) / |J|`. -/
theorem div_card_normSq_le_maxFibreWeight {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] [Nonempty J] (π : I → J) (w : I → ℂ) :
    finiteL2NormSq w / (Fintype.card J : ℝ) ≤ maxFibreWeight π w := by
  have hcard_pos : (0 : ℝ) < (Fintype.card J : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hcard_pos, ← sum_fibreWeight_eq_normSq π w]
  calc
    (∑ a : J, fibreWeight π w a) ≤ ∑ _a : J, maxFibreWeight π w :=
      Finset.sum_le_sum fun a _ => fibreWeight_le_maxFibreWeight π w a
    _ = maxFibreWeight π w * (Fintype.card J : ℝ) := by
      simp [mul_comm]

/-! ## Part II: Unitary cyclic DFT invariance and zero-mode multiplicity retention -/

/-- Unitary `ℓ²`-normalized discrete Fourier transform on `ZMod q`. -/
def normCyclicDFT {q : ℕ} [NeZero q] (f : ZMod q → ℂ) : ZMod q → ℂ :=
  fun k => ((Real.sqrt q : ℝ) : ℂ)⁻¹ * ZMod.dft f k

/-- Adjoint / inverse `ℓ²`-normalized discrete Fourier transform on `ZMod q`. -/
def normCyclicDFTInv {q : ℕ} [NeZero q] (g : ZMod q → ℂ) : ZMod q → ℂ :=
  fun j => ((Real.sqrt q : ℝ) : ℂ)⁻¹ *
    ∑ k : ZMod q, star (ZMod.stdAddChar (-(k * j))) * g k

/-- Zero-frequency removal `(P_{≠0} f)(j) = if j = 0 then 0 else f(j)` on `ZMod q`. -/
def zeroModeRemove {q : ℕ} (f : ZMod q → ℂ) : ZMod q → ℂ :=
  fun j => if j = 0 then 0 else f j

@[simp]
theorem zeroModeRemove_idem {q : ℕ} (f : ZMod q → ℂ) :
    zeroModeRemove (zeroModeRemove f) = zeroModeRemove f := by
  ext j
  by_cases hj : j = 0 <;> simp [zeroModeRemove, hj]

/-- Exact `ℓ²` Parseval isometry `‖normCyclicDFT f‖₂² = ‖f‖₂²`. -/
theorem normCyclicDFT_normSq {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    finiteL2NormSq (normCyclicDFT f) = finiteL2NormSq f := by
  have hq_pos : (0 : ℝ) < (q : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hsqrt_ne : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
  simp only [finiteL2NormSq, normCyclicDFT, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hq_pos.le,
    ← Finset.mul_sum, ← Complex.normSq_eq_norm_sq]
  rw [GaloisForLFunctions.RHTower.fieldOneFiniteCyclicFourier_parseval q f,
    inv_mul_cancel_left₀ hq_pos.ne']

/-- Exact Fourier inversion `normCyclicDFT (normCyclicDFTInv g) = g` on `ZMod q`. -/
theorem normCyclicDFT_comp_inv {q : ℕ} [NeZero q] (g : ZMod q → ℂ) :
    normCyclicDFT (normCyclicDFTInv g) = g := by
  have hq_pos : (0 : ℝ) < (q : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hsq : ((Real.sqrt q : ℝ) : ℂ)⁻¹ * ((Real.sqrt q : ℝ) : ℂ)⁻¹ = (q : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt hq_pos.le, Complex.ofReal_natCast]
  ext l
  simp only [normCyclicDFT, ZMod.dft_apply, normCyclicDFTInv, smul_eq_mul]
  have hpull :
      ((Real.sqrt q : ℝ) : ℂ)⁻¹ *
        (∑ j : ZMod q, ZMod.stdAddChar (-(j * l)) *
          (((Real.sqrt q : ℝ) : ℂ)⁻¹ *
            ∑ k : ZMod q, star (ZMod.stdAddChar (-(k * j))) * g k)) =
      (q : ℂ)⁻¹ * ∑ k : ZMod q, g k *
        ∑ j : ZMod q, star (ZMod.stdAddChar (-(k * j))) * ZMod.stdAddChar (-(l * j)) := by
    calc
      ((Real.sqrt q : ℝ) : ℂ)⁻¹ *
          (∑ j : ZMod q, ZMod.stdAddChar (-(j * l)) *
            (((Real.sqrt q : ℝ) : ℂ)⁻¹ *
              ∑ k : ZMod q, star (ZMod.stdAddChar (-(k * j))) * g k))
        = (((Real.sqrt q : ℝ) : ℂ)⁻¹ * ((Real.sqrt q : ℝ) : ℂ)⁻¹) *
            ∑ j : ZMod q, ∑ k : ZMod q,
              g k * (star (ZMod.stdAddChar (-(k * j))) * ZMod.stdAddChar (-(l * j))) := by
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_comm j l]
            ring
      _ = (q : ℂ)⁻¹ * ∑ k : ZMod q, g k *
            ∑ j : ZMod q, star (ZMod.stdAddChar (-(k * j))) * ZMod.stdAddChar (-(l * j)) := by
            rw [hsq, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  rw [hpull]
  simp_rw [GaloisForLFunctions.RHTower.fieldOneFiniteCyclicFourier_orthogonality q]
  simp
  rw [mul_comm (g l), ← mul_assoc, inv_mul_cancel₀ hqC, one_mul]

/-- Exact `ℓ²` isometry `‖normCyclicDFTInv g‖₂² = ‖g‖₂²` deduced from Parseval + inversion. -/
theorem normCyclicDFTInv_normSq {q : ℕ} [NeZero q] (g : ZMod q → ℂ) :
    finiteL2NormSq (normCyclicDFTInv g) = finiteL2NormSq g := by
  rw [← normCyclicDFT_normSq (normCyclicDFTInv g), normCyclicDFT_comp_inv]

/-- Composing a weighted pullback with `normCyclicDFT` preserves the exact operator norm
`maxFibreWeight π w`, attained on a unit-norm dual plane wave `f_* = normCyclicDFTInv δ_{a_*}`. -/
theorem weightedPullback_comp_normCyclicDFT_normSq_le {I : Type*} [Fintype I]
    {q : ℕ} [NeZero q] (π : I → ZMod q) (w : I → ℂ) (f : ZMod q → ℂ) :
    finiteL2NormSq (weightedPullback π w (normCyclicDFT f)) ≤
      maxFibreWeight π w * finiteL2NormSq f := by
  rw [← normCyclicDFT_normSq f]
  exact weightedPullback_normSq_le_maxFibreWeight π w (normCyclicDFT f)

theorem exists_unit_normSq_weightedPullback_comp_normCyclicDFT_eq {I : Type*} [Fintype I]
    {q : ℕ} [NeZero q] (π : I → ZMod q) (w : I → ℂ) :
    ∃ f₀ : ZMod q → ℂ, finiteL2NormSq f₀ = 1 ∧
      finiteL2NormSq (weightedPullback π w (normCyclicDFT f₀)) = maxFibreWeight π w := by
  obtain ⟨a₀, ha₀_unit, ha₀_max⟩ := exists_indicator_weightedPullback_normSq_eq_maxFibreWeight π w
  refine ⟨normCyclicDFTInv (unitIndicator a₀), ?_, ?_⟩
  · rw [normCyclicDFTInv_normSq, ha₀_unit]
  · rw [normCyclicDFT_comp_inv, ha₀_max]

private lemma stdAddChar_zero_eq_one {q : ℕ} [NeZero q] :
    (ZMod.stdAddChar (0 : ZMod q) : ℂ) = 1 := by
  have hmul : (ZMod.stdAddChar (0 : ZMod q) : ℂ) * ZMod.stdAddChar (0 : ZMod q) =
      ZMod.stdAddChar (0 : ZMod q) := by
    rw [← AddChar.map_add_eq_mul, zero_add]
  have hnorm : ‖(ZMod.stdAddChar (0 : ZMod q) : ℂ)‖ = 1 := by
    simp only [ZMod.stdAddChar_apply, Circle.norm_coe]
  have hne : (ZMod.stdAddChar (0 : ZMod q) : ℂ) ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hnorm; norm_num at hnorm
  exact mul_left_cancel₀ hne (hmul.trans (mul_one _).symm)

private lemma normCyclicDFT_unitIndicator_apply {q : ℕ} [NeZero q] (b k : ZMod q) :
    normCyclicDFT (unitIndicator b) k =
      ((Real.sqrt q : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (-(b * k)) := by
  simp only [normCyclicDFT, ZMod.dft_apply, unitIndicator, smul_eq_mul]
  congr 1
  rw [Finset.sum_eq_single b]
  · simp
  · intro j _ hjb
    simp [hjb]
  · intro hnot
    exact absurd (Finset.mem_univ b) hnot

/-- Even after zero-mode removal `zeroModeRemove` (`q ≥ 2`), the unit coordinate impulse `δ₁`
satisfies `zeroModeRemove δ₁ = δ₁`, `‖δ₁‖₂² = 1`, and achieves the exact dense-window lower bound
`‖T_{π, w}(normCyclicDFT (zeroModeRemove δ₁))‖₂² = ‖w‖₂² / q`. -/
theorem weightedPullback_comp_normCyclicDFT_zeroModeRemoved_impulse_eq
    {I : Type*} [Fintype I] {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (π : I → ZMod q) (w : I → ℂ) :
    zeroModeRemove (unitIndicator (1 : ZMod q)) = unitIndicator (1 : ZMod q) ∧
      finiteL2NormSq (unitIndicator (1 : ZMod q)) = 1 ∧
      finiteL2NormSq (weightedPullback π w
        (normCyclicDFT (zeroModeRemove (unitIndicator (1 : ZMod q))))) =
          finiteL2NormSq w / (q : ℝ) := by
  have hone_ne : (1 : ZMod q) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    have h1 : ((1 : ℕ) : ZMod q).val = 1 % q := ZMod.val_natCast (n := q) 1
    rw [Nat.cast_one, Nat.mod_eq_of_lt (by omega : 1 < q)] at h1
    rw [h1, ZMod.val_zero] at hv
    omega
  have hzm : zeroModeRemove (unitIndicator (1 : ZMod q)) = unitIndicator (1 : ZMod q) := by
    ext j
    by_cases hj : j = 0
    · subst hj
      simp [zeroModeRemove, unitIndicator, hone_ne.symm]
    · simp [zeroModeRemove, hj]
  refine ⟨hzm, finiteL2NormSq_unitIndicator _, ?_⟩
  rw [hzm, weightedPullback_normSq_eq_sum_fibreWeight]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ a : ZMod q, ‖normCyclicDFT (unitIndicator (1 : ZMod q)) a‖ ^ 2 = (q : ℝ)⁻¹ := by
    intro a
    rw [normCyclicDFT_unitIndicator_apply, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), ZMod.stdAddChar_apply, Circle.norm_coe,
      mul_one, inv_pow, Real.sq_sqrt hq_pos.le]
  simp_rw [hterm, ← Finset.sum_mul, sum_fibreWeight_eq_normSq, div_eq_mul_inv]

/-- Zero-mode-removed worst-fibre retention (`q ≥ 2`): projecting the maximizing dual plane wave
onto `{f : f 0 = 0}` produces a nonzero zero-mode-free vector `f₀` (`‖f₀‖₂² = (q - 1) / q`) with
`‖T_{π, w}(normCyclicDFT f₀)‖₂² ≥ ((q - 1) / q) * ‖f₀‖₂² * maxFibreWeight π w`. -/
theorem exists_zeroModeRemoved_weightedPullback_ge
    {I : Type*} [Fintype I] {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (π : I → ZMod q) (w : I → ℂ) :
    ∃ f₀ : ZMod q → ℂ, zeroModeRemove f₀ = f₀ ∧
      finiteL2NormSq f₀ = ((q : ℝ) - 1) / (q : ℝ) ∧
      (((q : ℝ) - 1) / (q : ℝ)) * finiteL2NormSq f₀ * maxFibreWeight π w ≤
        finiteL2NormSq (weightedPullback π w (normCyclicDFT f₀)) := by
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fibreWeight π w)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let g₀ : ZMod q → ℂ := normCyclicDFTInv (unitIndicator a₀)
  let f₀ : ZMod q → ℂ := zeroModeRemove g₀
  have hf₀_zm : zeroModeRemove f₀ = f₀ := zeroModeRemove_idem g₀
  have hg₀_zero : g₀ 0 = ((Real.sqrt q : ℝ) : ℂ)⁻¹ := by
    dsimp only [g₀]
    simp only [normCyclicDFTInv, unitIndicator, mul_zero, neg_zero]
    rw [Finset.sum_eq_single a₀]
    · rw [if_pos rfl, mul_one, stdAddChar_zero_eq_one, star_one, mul_one]
    · intro k _ hka
      rw [if_neg hka, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ a₀) hnot
  have hsplit : g₀ = f₀ + fun j => g₀ 0 * unitIndicator 0 j := by
    ext j
    by_cases hj : j = 0
    · subst hj; simp [f₀, zeroModeRemove, unitIndicator]
    · simp [f₀, zeroModeRemove, unitIndicator, hj]
  have horth : finiteL2Inner f₀ (fun j => g₀ 0 * unitIndicator 0 j) = 0 := by
    simp only [finiteL2Inner]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = 0
    · subst hj; simp [f₀, zeroModeRemove]
    · simp [unitIndicator, hj]
  have hf₀_norm : finiteL2NormSq f₀ = ((q : ℝ) - 1) / (q : ℝ) := by
    have h1 : finiteL2NormSq g₀ = 1 := by
      dsimp only [g₀]
      rw [normCyclicDFTInv_normSq, finiteL2NormSq_unitIndicator]
    have h2 : finiteL2NormSq (fun j : ZMod q => g₀ 0 * unitIndicator 0 j) = (q : ℝ)⁻¹ := by
      simp only [finiteL2NormSq, unitIndicator]
      rw [Finset.sum_eq_single (0 : ZMod q)]
      · rw [if_pos rfl, mul_one, hg₀_zero, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hq_pos.le]
      · intro j _ hj; simp [hj]
      · intro hnot; exact absurd (Finset.mem_univ 0) hnot
    have hpyth : finiteL2NormSq g₀ =
        finiteL2NormSq f₀ + finiteL2NormSq (fun j : ZMod q => g₀ 0 * unitIndicator 0 j) := by
      conv_lhs => rw [hsplit]
      exact finiteL2NormSq_add_of_inner_eq_zero horth
    rw [h1, h2] at hpyth
    have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
    field_simp [hq_ne] at hpyth ⊢
    linarith only [hpyth]
  have hdf₀_a₀ : normCyclicDFT f₀ a₀ = ((((q : ℝ) - 1) / (q : ℝ) : ℝ) : ℂ) := by
    have hlin : normCyclicDFT g₀ a₀ =
        normCyclicDFT f₀ a₀ + g₀ 0 * normCyclicDFT (unitIndicator 0) a₀ := by
      conv_lhs => rw [hsplit]
      simp only [normCyclicDFT, ZMod.dft_apply, Pi.add_apply, smul_eq_mul,
        mul_add, Finset.sum_add_distrib]
      congr 1
      rw [← mul_assoc, mul_comm (g₀ 0), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hg₀_dft : normCyclicDFT g₀ a₀ = 1 := by
      dsimp only [g₀]
      rw [normCyclicDFT_comp_inv, unitIndicator, if_pos rfl]
    have hu0_dft : normCyclicDFT (unitIndicator 0) a₀ = ((Real.sqrt q : ℝ) : ℂ)⁻¹ := by
      rw [normCyclicDFT_unitIndicator_apply, zero_mul, neg_zero, stdAddChar_zero_eq_one, mul_one]
    rw [hg₀_dft, hg₀_zero, hu0_dft] at hlin
    have hsq : ((Real.sqrt q : ℝ) : ℂ)⁻¹ * ((Real.sqrt q : ℝ) : ℂ)⁻¹ = ((q : ℝ) : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt hq_pos.le]
    rw [hsq] at hlin
    have hq_neC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have hsub : normCyclicDFT f₀ a₀ = 1 - ((q : ℝ) : ℂ)⁻¹ := eq_sub_of_add_eq hlin.symm
    rw [hsub]
    push_cast
    field_simp [hq_neC]
  refine ⟨f₀, hf₀_zm, hf₀_norm, ?_⟩
  rw [weightedPullback_normSq_eq_sum_fibreWeight]
  have hsingle : fibreWeight π w a₀ * ‖normCyclicDFT f₀ a₀‖ ^ 2 ≤
      ∑ a : ZMod q, fibreWeight π w a * ‖normCyclicDFT f₀ a‖ ^ 2 :=
    Finset.single_le_sum (f := fun a : ZMod q => fibreWeight π w a * ‖normCyclicDFT f₀ a‖ ^ 2)
      (fun a _ => mul_nonneg (fibreWeight_nonneg π w a) (sq_nonneg _))
      (Finset.mem_univ a₀)
  have hnorm_a₀ : ‖normCyclicDFT f₀ a₀‖ = ((q : ℝ) - 1) / (q : ℝ) := by
    rw [hdf₀_a₀, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (by linarith only [hq_ge]) hq_pos.le)]
  rw [hnorm_a₀, ← ha₀] at hsingle
  have heq : (((q : ℝ) - 1) / (q : ℝ)) * finiteL2NormSq f₀ * maxFibreWeight π w =
      maxFibreWeight π w * (((q : ℝ) - 1) / (q : ℝ)) ^ 2 := by
    rw [hf₀_norm]; ring
  rw [heq]
  exact hsingle

/-! ## Part III: Pre-Cauchy projection Pythagoras law and empirical-vs-model discrepancy -/

/-- Predicate expressing that `P : (I → ℂ) → (I → ℂ)` is an additive `ℓ²`-self-adjoint idempotent
(orthogonal projection on finite `ℓ²(I)`). -/
structure IsFiniteOrthoProj {I : Type*} [Fintype I] (P : (I → ℂ) → (I → ℂ)) : Prop where
  map_sub : ∀ u v : I → ℂ, P (u - v) = P u - P v
  idem : ∀ u : I → ℂ, P (P u) = P u
  symm : ∀ u v : I → ℂ, finiteL2Inner (P u) v = finiteL2Inner u (P v)

theorem IsFiniteOrthoProj.residual_orth_proj {I : Type*} [Fintype I]
    {P : (I → ℂ) → (I → ℂ)} (hP : IsFiniteOrthoProj P) (u v : I → ℂ) :
    finiteL2Inner (u - P u) (P v) = 0 := by
  rw [finiteL2Inner_sub_left, hP.symm u (P v), hP.idem v, sub_self]

theorem IsFiniteOrthoProj.proj_orth_residual {I : Type*} [Fintype I]
    {P : (I → ℂ) → (I → ℂ)} (hP : IsFiniteOrthoProj P) (u v : I → ℂ) :
    finiteL2Inner (P u) (v - P v) = 0 := by
  rw [← finiteL2Inner_conj_symm (v - P v) (P u), hP.residual_orth_proj v u, map_zero]

/-- Exact projection Pythagoras law `‖u‖₂² = ‖u - P u‖₂² + ‖P u‖₂²`. -/
theorem IsFiniteOrthoProj.normSq_eq_residual_add_proj {I : Type*} [Fintype I]
    {P : (I → ℂ) → (I → ℂ)} (hP : IsFiniteOrthoProj P) (u : I → ℂ) :
    finiteL2NormSq u = finiteL2NormSq (u - P u) + finiteL2NormSq (P u) := by
  have hdecomp : u = (u - P u) + P u := (sub_add_cancel u (P u)).symm
  conv_lhs => rw [hdecomp]
  exact finiteL2NormSq_add_of_inner_eq_zero (hP.residual_orth_proj u u)

/-- **Model-centered Pythagoras decomposition:** whenever `M β` lies in the range of `P`
(`P (M β) = M β`), the model-centered vector `F β - M β` splits orthogonally into the empirical
residual `F β - P (F β)` and the empirical-to-model discrepancy `P (F β) - M β`. -/
theorem l2NormSq_centered_eq_proj_residual_add_discrepancy
    {I J : Type*} [Fintype I] {P : (I → ℂ) → (I → ℂ)} (hP : IsFiniteOrthoProj P)
    (F M : (J → ℂ) → (I → ℂ)) (hM : ∀ β : J → ℂ, P (M β) = M β) (β : J → ℂ) :
    finiteL2NormSq (F β - M β) =
      finiteL2NormSq (F β - P (F β)) + finiteL2NormSq (P (F β) - M β) := by
  have hrange : P (P (F β) - M β) = P (F β) - M β := by
    rw [hP.map_sub, hP.idem, hM β]
  have horth : finiteL2Inner (F β - P (F β)) (P (F β) - M β) = 0 := by
    rw [← hrange]
    exact hP.residual_orth_proj (F β) (P (F β) - M β)
  have hdecomp : F β - M β = (F β - P (F β)) + (P (F β) - M β) := by abel
  conv_lhs => rw [hdecomp]
  exact finiteL2NormSq_add_of_inner_eq_zero horth

/-- **Exact pre-Cauchy bilinear splitting:** for any model `M` in `ran(P)`, subtracting the model
main term `⟪α, M β⟫` leaves the orthogonal sum of the empirical spectral pairing and the
progression-mean discrepancy pairing `⟪P α, P (F β) - M β⟫`. -/
theorem bilinear_sub_model_eq_proj_residual_add_discrepancy
    {I J : Type*} [Fintype I] {P : (I → ℂ) → (I → ℂ)} (hP : IsFiniteOrthoProj P)
    (F M : (J → ℂ) → (I → ℂ)) (hM : ∀ β : J → ℂ, P (M β) = M β)
    (α : I → ℂ) (β : J → ℂ) :
    finiteL2Inner α (F β) - finiteL2Inner α (M β) =
      finiteL2Inner (α - P α) (F β - P (F β)) +
        finiteL2Inner (P α) (P (F β) - M β) := by
  have hrange : P (P (F β) - M β) = P (F β) - M β := by
    rw [hP.map_sub, hP.idem, hM β]
  have hα : α = (α - P α) + P α := (sub_add_cancel α (P α)).symm
  have hF : F β - M β = (F β - P (F β)) + (P (F β) - M β) := by abel
  have horth1 : finiteL2Inner (α - P α) (P (F β) - M β) = 0 := by
    rw [← hrange]
    exact hP.residual_orth_proj α (P (F β) - M β)
  have horth2 : finiteL2Inner (P α) (F β - P (F β)) = 0 :=
    hP.proj_orth_residual α (F β)
  rw [← finiteL2Inner_sub_right, hF]
  conv_lhs => rw [hα]
  rw [finiteL2Inner_add_left, finiteL2Inner_add_right, finiteL2Inner_add_right,
    horth1, horth2, add_zero, zero_add]

/-- **Mean-zero pre-Cauchy bypass:** when `P α = 0` and `P (M β) = M β`, both the model main term
and the empirical-to-model discrepancy vanish identically, so `‖⟪α, F β⟫‖` is bounded directly by
`‖α‖₂ * ‖F β - P (F β)‖₂ ≤ ‖α‖₂ * ‖F β - M β‖₂`. -/
theorem norm_bilinear_le_of_proj_eq_zero
    {I J : Type*} [Fintype I] {P : (I → ℂ) → (I → ℂ)} (hP : IsFiniteOrthoProj P)
    (F M : (J → ℂ) → (I → ℂ)) (hM : ∀ β : J → ℂ, P (M β) = M β)
    {α : I → ℂ} (hα : P α = 0) (β : J → ℂ) :
    finiteL2Inner α (F β) = finiteL2Inner α (F β - P (F β)) ∧
      ‖finiteL2Inner α (F β)‖ ≤
        Real.sqrt (finiteL2NormSq α) * Real.sqrt (finiteL2NormSq (F β - P (F β))) ∧
      ‖finiteL2Inner α (F β)‖ ≤
        Real.sqrt (finiteL2NormSq α) * Real.sqrt (finiteL2NormSq (F β - M β)) := by
  have hPα_F : finiteL2Inner α (P (F β)) = 0 := by
    rw [← hP.symm α (F β), hα]
    simp [finiteL2Inner]
  have heq : finiteL2Inner α (F β) = finiteL2Inner α (F β - P (F β)) := by
    rw [finiteL2Inner_sub_right, hPα_F, sub_zero]
  have hbound1 : ‖finiteL2Inner α (F β)‖ ≤
      Real.sqrt (finiteL2NormSq α) * Real.sqrt (finiteL2NormSq (F β - P (F β))) := by
    rw [heq]
    exact norm_finiteL2Inner_le α (F β - P (F β))
  have hle_norm : finiteL2NormSq (F β - P (F β)) ≤ finiteL2NormSq (F β - M β) := by
    rw [l2NormSq_centered_eq_proj_residual_add_discrepancy hP F M hM β]
    linarith only [finiteL2NormSq_nonneg (P (F β) - M β)]
  refine ⟨heq, hbound1, hbound1.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle_norm) (Real.sqrt_nonneg _)

/-! ## Axiom audit -/

#print axioms weightedPullback_normSq_le_maxFibreWeight
#print axioms exists_indicator_weightedPullback_normSq_eq_maxFibreWeight
#print axioms div_card_normSq_le_maxFibreWeight
#print axioms normCyclicDFT_normSq
#print axioms normCyclicDFT_comp_inv
#print axioms exists_unit_normSq_weightedPullback_comp_normCyclicDFT_eq
#print axioms weightedPullback_comp_normCyclicDFT_zeroModeRemoved_impulse_eq
#print axioms exists_zeroModeRemoved_weightedPullback_ge
#print axioms l2NormSq_centered_eq_proj_residual_add_discrepancy
#print axioms bilinear_sub_model_eq_proj_residual_add_discrepancy
#print axioms norm_bilinear_le_of_proj_eq_zero

end
end GaloisForLFunctions.Goldbach.Parity
