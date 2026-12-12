import Mathlib.NumberTheory.Bertrand
import GaloisForLFunctions.RHTower.HarmonicLogMascheroni
import GaloisForLFunctions.RHTower.DirichletSummatorySwap
import GaloisForLFunctions.RHTower.DirichletPolyBoundedAbel
import GaloisForLFunctions.RHTower.DirichletUniformAbel
import GaloisForLFunctions.RHTower.Sieve.VaughanTypeIIEstimate
import GaloisForLFunctions.RHTower.BoundedExponentPoissonNonlanding

/-!
# Bertrand Nonvanishing, Sharp-Cutoff Double-Pole Divergence, and Barban–Vehov Convergence

This module establishes the arithmetic and analytic core of reflected Vaughan pole annihilation:

1. **Universal Bertrand Nonvanishing and Strict Unit Bound of Truncated Harmonic Möbius Sums:**
   For every cutoff `U ≥ 1`, `harmonicMoebiusPartial U = ∑_{1 ≤ d ≤ U} μ(d) / d` satisfies
   `((∏_{1 ≤ d ≤ U} d) : ℝ)⁻¹ ≤ |harmonicMoebiusPartial U| ≤ 1` (and `≤ (U - 1) / U < 1` for
   `U ≥ 2`), hence `harmonicMoebiusPartial U ≠ 0`.

2. **Sharp-Cutoff Double-Pole Divergence of Parity-Cleared Vaughan Dual Bilinear Sums:**
   For all `U ≥ 1`, `V ≥ 1`, and every `s ∈ ℂ` with `0 < Re s < 1`,
   `(∑_{1 ≤ k ≤ K} c_{U,V}(k) k^{s - 1}) / (K^s log K) → (M_U(1) M_V(1)) / (2 s) ≠ 0` as `K → ∞`,
   so its norm diverges to `+∞`.

3. **Explicit `[1, 4U]` Barban–Vehov Pole-Cleared Bilinearization (`Re w > 1 / 2`):**
   Adding `-M_U(1) / (∑_{U < d ≤ 4U} 1 / d)` on `U < d ≤ 4U` produces `poleClearedMoebius U`
   with `|poleClearedMoebius U d| ≤ 1` and exact residue annihilation
   `∑_{1 ≤ d ≤ 4U} poleClearedMoebius U d / d = 0`. Convolving against `1` preserves sub-horizon
   vanishing on `[1, U]` while collapsing summatory drift from linear `-M_U(1) X` to
   `|∑_{1 ≤ n ≤ X} poleClearedTypeIIShort U n| ≤ 4 U + 1`. Symmetric hyperbola splitting yields
   unconditional convergence of `poleClearedBilinearDirichletPoly U V K w` across `Re w > 1 / 2`
   (`w ≠ 1`) with an explicit `ζ`-free truncation bound, while annihilating every prime `p`.

4. **Linear All-Strip Barban–Vehov Convergence (`Re w > 0`) and Margin-Free Quadratic Cutoff:**
   Because `|∑_{1 ≤ n ≤ X} poleClearedTypeIIShort U n| ≤ 4 U + 1` has exponent `α = 0`, the linear
   short Dirichlet polynomial `poleClearedShortDirichletPoly U K w = ∑_{U < n ≤ K} τ̃_U(n) n^{-w}`
   converges unconditionally across the **entire** right half-plane `0 < Re w` (`w ≠ 1`) to
   `1 - ζ(w) M̃_U(w)` with tail `≤ 2 (4 U + 1) (1 + ‖w‖ / Re w) (K + 1)^{-Re w}`. Across all
   `1 / 2 ≤ Re w` (`w ≠ 1`, including on the critical line `Re w = 1 / 2`), the `Re w - 1 / 2`-free
   quadratic cutoff `64 (4 U + 1)^2 (1 + 2 ‖w‖)^2 ≤ K + 1` makes the `ζ`-free tail `≤ 1 / 4`.
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Set Finset
open scoped BigOperators Topology ArithmeticFunction

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

/-! ### Part 1: Universal Bertrand Nonvanishing and Unit Bound of `harmonicMoebiusPartial` -/

/-- Truncated harmonic Möbius sum `M_U(1) = ∑_{1 ≤ d ≤ U} μ(d) / d`. -/
def harmonicMoebiusPartial (U : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 U, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)

@[simp]
theorem harmonicMoebiusPartial_zero : harmonicMoebiusPartial 0 = 0 := by
  simp [harmonicMoebiusPartial]

@[simp]
theorem harmonicMoebiusPartial_one : harmonicMoebiusPartial 1 = 1 := by
  simp [harmonicMoebiusPartial]

/-- **Quantitative Bertrand lower bound on `|harmonicMoebiusPartial U|`:**
for every `U ≥ 1`, `((∏_{1 ≤ d ≤ U} d) : ℝ)⁻¹ ≤ |harmonicMoebiusPartial U|`. -/
theorem inv_prod_le_abs_harmonicMoebiusPartial {U : ℕ} (hU : 1 ≤ U) :
    (((∏ d ∈ Finset.Icc 1 U, d : ℕ) : ℝ))⁻¹ ≤ |harmonicMoebiusPartial U| := by
  rcases eq_or_lt_of_le hU with rfl | hU2
  · simp [harmonicMoebiusPartial_one]
  · have hm0 : U / 2 ≠ 0 := by omega
    obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul (U / 2) hm0
    have hpU : p ≤ U := by omega
    have hp1 : 1 ≤ p := hp.pos
    have hp_mem : p ∈ Finset.Icc 1 U := Finset.mem_Icc.mpr ⟨hp1, hpU⟩
    have huniq : ∀ d ∈ Finset.Icc 1 U, p ∣ d → d = p := by
      intro d hd hpd
      obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
      rcases hpd with ⟨k, rfl⟩
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hk_z : k = 0 := by omega
        rw [hk_z, mul_zero] at hd1
        omega
      have hk_le1 : k ≤ 1 := by
        by_contra hk2
        have h2k : 2 * p ≤ p * k := by
          calc 2 * p = p * 2 := mul_comm 2 p
            _ ≤ p * k := Nat.mul_le_mul_left p (by omega)
        omega
      have hk_eq : k = 1 := by omega
      rw [hk_eq, mul_one]
    set S : Finset ℕ := (Finset.Icc 1 U).erase p
    set P : ℕ := ∏ d ∈ S, d
    have hprod_split : (∏ d ∈ Finset.Icc 1 U, d) = p * P :=
      (Finset.mul_prod_erase (Finset.Icc 1 U) (fun d => d) hp_mem).symm
    have hp_ndvd_P : ¬ p ∣ P := by
      intro hdiv
      rw [hp.prime.dvd_finsetProd_iff] at hdiv
      obtain ⟨d, hdS, hpd⟩ := hdiv
      exact (Finset.ne_of_mem_erase hdS) (huniq d (Finset.mem_of_mem_erase hdS) hpd)
    have hP_pos : 0 < P :=
      Finset.prod_pos fun d hd => (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hd)).1
    have hL_pos : (0 : ℝ) < ((p * P : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos hp.pos hP_pos
    set Z : ℤ := -(P : ℤ) + (p : ℤ) * ∑ d ∈ S, ArithmeticFunction.moebius d * ((P / d : ℕ) : ℤ)
    have hZ_ne : Z ≠ 0 := by
      intro hZ0
      have hdvdZ : (p : ℤ) ∣ (P : ℤ) := by
        refine ⟨∑ d ∈ S, ArithmeticFunction.moebius d * ((P / d : ℕ) : ℤ), ?_⟩
        dsimp only [Z] at hZ0
        linarith
      exact hp_ndvd_P (Int.natCast_dvd_natCast.mp hdvdZ)
    have hZ_ge1 : (1 : ℝ) ≤ |(Z : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |Z| := Int.one_le_abs hZ_ne
      have h2 : ((1 : ℤ) : ℝ) ≤ ((|Z| : ℤ) : ℝ) := by exact_mod_cast h1
      simpa only [Int.cast_one, Int.cast_abs] using h2
    have hZ_eq : ((p * P : ℕ) : ℝ) * harmonicMoebiusPartial U = (Z : ℝ) := by
      unfold harmonicMoebiusPartial
      rw [← Finset.add_sum_erase (Finset.Icc 1 U)
        (fun d => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) hp_mem]
      rw [mul_add, Finset.mul_sum]
      have hp_neR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hhead :
          ((p * P : ℕ) : ℝ) * ((ArithmeticFunction.moebius p : ℝ) / (p : ℝ)) = -(P : ℝ) := by
        rw [ArithmeticFunction.moebius_apply_prime hp, Nat.cast_mul]
        field_simp [hp_neR]
        ring
      have htail :
          ∑ d ∈ S, ((p * P : ℕ) : ℝ) * ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) =
            (p : ℝ) * ∑ d ∈ S, (ArithmeticFunction.moebius d : ℝ) * ((P / d : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hdS => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hdS)).1
        have hd_neR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hd_dvd : d ∣ P := Finset.dvd_prod_of_mem (fun x => x) hdS
        have hPd : ((P / d : ℕ) : ℝ) * (d : ℝ) = (P : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel hd_dvd
        have hPd' : ((P / d : ℕ) : ℝ) = (P : ℝ) / (d : ℝ) :=
          (eq_div_iff hd_neR).mpr hPd
        rw [Nat.cast_mul, hPd']
        ring
      rw [hhead, htail]
      dsimp only [Z]
      simp only [Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_sum, Int.cast_natCast]
    rw [hprod_split, inv_le_iff_one_le_mul₀ hL_pos]
    calc (1 : ℝ) ≤ |(Z : ℝ)| := hZ_ge1
      _ = |((p * P : ℕ) : ℝ) * harmonicMoebiusPartial U| := by rw [← hZ_eq]
      _ = ((p * P : ℕ) : ℝ) * |harmonicMoebiusPartial U| := by
        rw [abs_mul, abs_of_pos hL_pos]
      _ = |harmonicMoebiusPartial U| * ((p * P : ℕ) : ℝ) := mul_comm _ _

/-- **Universal nonvanishing of `harmonicMoebiusPartial U`:**
for every `U ≥ 1`, `∑_{1 ≤ d ≤ U} μ(d) / d ≠ 0`. -/
theorem harmonicMoebiusPartial_ne_zero {U : ℕ} (hU : 1 ≤ U) :
    harmonicMoebiusPartial U ≠ 0 := by
  intro h0
  have hpos : (0 : ℝ) < (((∏ d ∈ Finset.Icc 1 U, d : ℕ) : ℝ))⁻¹ := by
    refine inv_pos.mpr ?_
    exact_mod_cast (Finset.prod_pos fun d hd => (Finset.mem_Icc.mp hd).1)
  have hle := inv_prod_le_abs_harmonicMoebiusPartial hU
  rw [h0, abs_zero] at hle
  linarith

private lemma abs_moebius_cast_le_one (d : ℕ) :
    |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> simp [h]

private lemma sum_moebius_mul_floor_eq_one {U : ℕ} (hU : 1 ≤ U) :
    (∑ d ∈ Finset.Icc 1 U, (ArithmeticFunction.moebius d : ℝ) * ((U / d : ℕ) : ℝ)) = 1 := by
  have hswap :=
    _root_.RHTower.sum_Icc_mul_apply
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ) U
  have hmz :
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = 1 :=
    ArithmeticFunction.coe_moebius_mul_coe_zeta
  rw [hmz] at hswap
  have hlhs : (∑ n ∈ Finset.Icc 1 U, (1 : ArithmeticFunction ℝ) n) = 1 := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro n _ hn1
      simp [hn1]
    · intro hnot
      exact False.elim (hnot (Finset.mem_Icc.mpr ⟨le_rfl, hU⟩))
  rw [hlhs] at hswap
  refine Eq.trans ?_ hswap.symm
  symm
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [ArithmeticFunction.intCoe_apply]
  congr 1
  have hcongr :
      (∑ m ∈ Finset.Icc 1 (U / d), (ArithmeticFunction.zeta : ArithmeticFunction ℝ) m) =
        ∑ _m ∈ Finset.Icc 1 (U / d), (1 : ℝ) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : m ≠ 0 := by
      have := (Finset.mem_Icc.mp hm).1
      omega
    simp [ArithmeticFunction.zeta_apply, hm0]
  rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]

/-- **Strict sub-unit bound on `harmonicMoebiusPartial U` for `U ≥ 2`:**
`|harmonicMoebiusPartial U| ≤ (U - 1) / U < 1`. -/
theorem abs_harmonicMoebiusPartial_le_sub_one_div {U : ℕ} (hU : 2 ≤ U) :
    |harmonicMoebiusPartial U| ≤ ((U : ℝ) - 1) / (U : ℝ) := by
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
  rw [le_div_iff₀ hU_pos]
  have hmul :
      (U : ℝ) * harmonicMoebiusPartial U =
        1 + ∑ d ∈ Finset.Icc 1 U,
          (ArithmeticFunction.moebius d : ℝ) * (((U % d : ℕ) : ℝ) / (d : ℝ)) := by
    unfold harmonicMoebiusPartial
    rw [Finset.mul_sum]
    have hsplit :
        ∀ d ∈ Finset.Icc 1 U,
          (U : ℝ) * ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) =
            (ArithmeticFunction.moebius d : ℝ) * ((U / d : ℕ) : ℝ) +
              (ArithmeticFunction.moebius d : ℝ) * (((U % d : ℕ) : ℝ) / (d : ℝ)) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_neR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdivmod : (U : ℝ) = (d : ℝ) * ((U / d : ℕ) : ℝ) + ((U % d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod U d).symm
      rw [hdivmod]
      field_simp [hd_neR]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
      sum_moebius_mul_floor_eq_one (by omega)]
  have htrim :
      (∑ d ∈ Finset.Icc 1 U,
          (ArithmeticFunction.moebius d : ℝ) * (((U % d : ℕ) : ℝ) / (d : ℝ))) =
        ∑ d ∈ Finset.Icc 2 (U - 1),
          (ArithmeticFunction.moebius d : ℝ) * (((U % d : ℕ) : ℝ) / (d : ℝ)) := by
    symm
    refine Finset.sum_subset (fun d hd => ?_) (fun d hd hnot => ?_)
    · obtain ⟨hd2, hdU1⟩ := Finset.mem_Icc.mp hd
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
      rw [Finset.mem_Icc, not_and_or] at hnot
      have hd_edge : d = 1 ∨ d = U := by omega
      rcases hd_edge with rfl | rfl
      · simp [Nat.mod_one]
      · simp [Nat.mod_self]
  have hrem_le :
      |∑ d ∈ Finset.Icc 2 (U - 1),
          (ArithmeticFunction.moebius d : ℝ) * (((U % d : ℕ) : ℝ) / (d : ℝ))| ≤
        (U : ℝ) - 2 := by
    calc |∑ d ∈ Finset.Icc 2 (U - 1),
            (ArithmeticFunction.moebius d : ℝ) * (((U % d : ℕ) : ℝ) / (d : ℝ))|
        ≤ ∑ d ∈ Finset.Icc 2 (U - 1),
            |(ArithmeticFunction.moebius d : ℝ) * (((U % d : ℕ) : ℝ) / (d : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 2 (U - 1), (1 : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
          have hmod_le : ((U % d : ℕ) : ℝ) ≤ (d : ℝ) := by
            exact_mod_cast (Nat.mod_lt U (by omega)).le
          have hfrac_le : |((U % d : ℕ) : ℝ) / (d : ℝ)| ≤ 1 := by
            rw [abs_of_nonneg (by positivity), div_le_one hd_pos]
            exact hmod_le
          rw [abs_mul]
          calc |(ArithmeticFunction.moebius d : ℝ)| * |((U % d : ℕ) : ℝ) / (d : ℝ)|
              ≤ 1 * 1 := mul_le_mul (abs_moebius_cast_le_one d) hfrac_le (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = (U : ℝ) - 2 := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          have hcard : U - 1 + 1 - 2 = U - 2 := by omega
          rw [hcard, Nat.cast_sub hU]
          norm_num
  calc |harmonicMoebiusPartial U| * (U : ℝ)
      = |(U : ℝ) * harmonicMoebiusPartial U| := by
        rw [mul_comm, abs_mul, abs_of_pos hU_pos]
    _ = |1 + ∑ d ∈ Finset.Icc 2 (U - 1),
          (ArithmeticFunction.moebius d : ℝ) * (((U % d : ℕ) : ℝ) / (d : ℝ))| := by
        rw [hmul, htrim]
    _ ≤ |1| + |∑ d ∈ Finset.Icc 2 (U - 1),
          (ArithmeticFunction.moebius d : ℝ) * (((U % d : ℕ) : ℝ) / (d : ℝ))| :=
        abs_add_le _ _
    _ ≤ 1 + ((U : ℝ) - 2) := by
        rw [abs_one]
        linarith
    _ = (U : ℝ) - 1 := by ring

/-- Uniform unit bound `|harmonicMoebiusPartial U| ≤ 1` for all `U : ℕ`. -/
theorem abs_harmonicMoebiusPartial_le_one (U : ℕ) :
    |harmonicMoebiusPartial U| ≤ 1 := by
  rcases U with _ | U
  · simp
  · rcases U with _ | U
    · simp
    · have h2 : 2 ≤ U + 2 := by omega
      refine (abs_harmonicMoebiusPartial_le_sub_one_div h2).trans ?_
      have hpos : (0 : ℝ) < ((U + 2 : ℕ) : ℝ) := by positivity
      rw [div_le_one hpos]
      linarith

/-! ### Part 2: Symmetric Hyperbola Convolution Identity and Sharp-Cutoff Double-Pole Divergence -/

/-- **Polymorphic symmetric hyperbola identity for Dirichlet convolutions:**
for any commutative ring `R`, any `f g : ArithmeticFunction R`, and any `N : ℕ`,
`∑_{1 ≤ n ≤ N} (f * g)(n)` decomposes around `m = Nat.sqrt N` into the `a ≤ m` strip, the `b ≤ m`
strip, minus the overlap square `[1, m] × [1, m]`. -/
theorem sum_Icc_mul_hyperbola {R : Type*} [CommRing R] (f g : ArithmeticFunction R) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (f * g) n =
      (∑ a ∈ Finset.Icc 1 (Nat.sqrt N), f a * ∑ b ∈ Finset.Icc 1 (N / a), g b) +
      (∑ b ∈ Finset.Icc 1 (Nat.sqrt N), g b * ∑ a ∈ Finset.Icc 1 (N / b), f a) -
      (∑ a ∈ Finset.Icc 1 (Nat.sqrt N), f a) * (∑ b ∈ Finset.Icc 1 (Nat.sqrt N), g b) := by
  rw [_root_.RHTower.sum_Icc_mul_apply f g N]
  set m : ℕ := Nat.sqrt N
  have hmN : m ≤ N := Nat.sqrt_le_self N
  have hIcc : ∀ M : ℕ, Finset.Icc 1 M = Finset.Ioc 0 M := fun M => by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hunion : Finset.Ioc 0 m ∪ Finset.Ioc m N = Finset.Ioc 0 N :=
    Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le m) hmN
  have hdisj : Disjoint (Finset.Ioc 0 m) (Finset.Ioc m N) :=
    Finset.Ioc_disjoint_Ioc_of_le le_rfl
  rw [hIcc N, ← hunion, Finset.sum_union hdisj, ← hIcc m]
  have hswap_tail :
      (∑ a ∈ Finset.Ioc m N, f a * ∑ b ∈ Finset.Icc 1 (N / a), g b) =
        ∑ b ∈ Finset.Icc 1 m, g b * ∑ a ∈ Finset.Ioc m (N / b), f a := by
    have hL :
        (∑ a ∈ Finset.Ioc m N, f a * ∑ b ∈ Finset.Icc 1 (N / a), g b) =
          ∑ x ∈ (Finset.Ioc m N).sigma (fun a => Finset.Icc 1 (N / a)), f x.1 * g x.2 := by
      rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    have hR :
        (∑ b ∈ Finset.Icc 1 m, g b * ∑ a ∈ Finset.Ioc m (N / b), f a) =
          ∑ y ∈ (Finset.Icc 1 m).sigma (fun b => Finset.Ioc m (N / b)), g y.1 * f y.2 := by
      rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _
    rw [hL, hR]
    refine Finset.sum_nbij' (fun x => ⟨x.2, x.1⟩) (fun y => ⟨y.2, y.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc] at hx ⊢
      obtain ⟨⟨hma, haN⟩, hb1, hbNa⟩ := hx
      have hba : b * a ≤ N := (Nat.le_div_iff_mul_le (by omega)).1 hbNa
      have hbm : b ≤ m := by
        by_contra hgt
        have hsq : (m + 1) * (m + 1) ≤ b * a :=
          Nat.mul_le_mul (by omega) (by omega)
        have hlt : N < (m + 1) * (m + 1) := Nat.lt_succ_sqrt N
        omega
      refine ⟨⟨hb1, hbm⟩, hma, (Nat.le_div_iff_mul_le (by omega)).2 ?_⟩
      rwa [mul_comm]
    · rintro ⟨b, a⟩ hy
      simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc] at hy ⊢
      obtain ⟨⟨hb1, hbm⟩, hma, haNb⟩ := hy
      have hab : a * b ≤ N := (Nat.le_div_iff_mul_le (by omega)).1 haNb
      have haN : a ≤ N := le_trans (Nat.le_mul_of_pos_right a (by omega)) hab
      refine ⟨⟨hma, haN⟩, hb1, (Nat.le_div_iff_mul_le (by omega)).2 ?_⟩
      rwa [mul_comm]
    · rintro ⟨a, b⟩ _; rfl
    · rintro ⟨b, a⟩ _; rfl
    · rintro ⟨a, b⟩ _; exact mul_comm (f a) (g b)
  rw [hswap_tail]
  have hcomplete :
      (∑ b ∈ Finset.Icc 1 m, g b * ∑ a ∈ Finset.Ioc m (N / b), f a) +
        (∑ a ∈ Finset.Icc 1 m, f a) * (∑ b ∈ Finset.Icc 1 m, g b) =
        ∑ b ∈ Finset.Icc 1 m, g b * ∑ a ∈ Finset.Icc 1 (N / b), f a := by
    rw [mul_comm (∑ a ∈ Finset.Icc 1 m, f a) (∑ b ∈ Finset.Icc 1 m, g b),
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← mul_add]
    congr 1
    obtain ⟨hb1, hbm⟩ := Finset.mem_Icc.mp hb
    have hm_le_Nb : m ≤ N / b := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc m * b ≤ m * m := Nat.mul_le_mul_left m hbm
        _ ≤ N := Nat.sqrt_le N
    rw [hIcc m, hIcc (N / b), add_comm,
      ← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le m) hm_le_Nb]
  have hring : ∀ (A B C D : R), B + D = C → A + B = A + C - D := fun _ _ _ _ h => by
    rw [← h]; ring
  exact hring _ _ _ _ hcomplete

private lemma real_mul_cpow_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℂ) :
    ((x * y : ℝ) : ℂ) ^ z = (x : ℂ) ^ z * (y : ℂ) ^ z := by
  have hxy : 0 < x * y := mul_pos hx hy
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hxyc : ((x * y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxy.ne'
  rw [Complex.cpow_def_of_ne_zero hxyc, Complex.cpow_def_of_ne_zero hxc,
    Complex.cpow_def_of_ne_zero hyc, ← Complex.ofReal_log hxy.le, ← Complex.ofReal_log hx.le,
    ← Complex.ofReal_log hy.le, Real.log_mul hx.ne' hy.ne', Complex.ofReal_add, ← Complex.exp_add]
  congr 1
  ring

private lemma nat_mul_cpow_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (z : ℂ) :
    ((a * b : ℕ) : ℂ) ^ z = (a : ℂ) ^ z * (b : ℂ) ^ z := by
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h := real_mul_cpow_eq ha0 hb0 z
  simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Nat.cast_mul] using h

private lemma real_div_cpow_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℂ) :
    ((x / y : ℝ) : ℂ) ^ z = (x : ℂ) ^ z / (y : ℂ) ^ z := by
  have hq : 0 < x / y := div_pos hx hy
  have hy_ne : (y : ℂ) ^ z ≠ 0 := by
    intro h0
    have hn := congrArg norm h0
    rw [norm_zero, Complex.norm_cpow_eq_rpow_re_of_pos hy] at hn
    exact (Real.rpow_pos_of_pos hy _).ne' hn
  rw [eq_div_iff hy_ne, ← real_mul_cpow_eq hq hy z, div_mul_cancel₀ x hy.ne']

/-- Multiplicative twist `(twistPow z f)(n) = f(n) · n^z` (`0` at `n = 0`). -/
def twistPow (z : ℂ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else (f n : ℂ) * (n : ℂ) ^ z, if_pos rfl⟩

@[simp]
theorem twistPow_apply_of_ne_zero (z : ℂ) (f : ArithmeticFunction ℝ) {n : ℕ} (hn : n ≠ 0) :
    twistPow z f n = (f n : ℂ) * (n : ℂ) ^ z := by
  change (if n = 0 then 0 else (f n : ℂ) * (n : ℂ) ^ z) = _
  rw [if_neg hn]

theorem twistPow_mul (z : ℂ) (f g : ArithmeticFunction ℝ) :
    twistPow z (f * g) = twistPow z f * twistPow z g := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [twistPow_apply_of_ne_zero z (f * g) hn0, ArithmeticFunction.mul_apply,
      ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hx1 : 1 ≤ x.1 := by
      by_contra h0
      have hz1 : x.1 = 0 := by omega
      rw [hz1, zero_mul] at hprod
      exact hn0 hprod.symm
    have hx2 : 1 ≤ x.2 := by
      by_contra h0
      have hz2 : x.2 = 0 := by omega
      rw [hz2, mul_zero] at hprod
      exact hn0 hprod.symm
    rw [twistPow_apply_of_ne_zero z f (by omega), twistPow_apply_of_ne_zero z g (by omega),
      ← hprod, nat_mul_cpow_eq hx1 hx2 z, Complex.ofReal_mul]
    ring

theorem twistPow_add (z : ℂ) (f g : ArithmeticFunction ℝ) :
    twistPow z (f + g) = twistPow z f + twistPow z g := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [ArithmeticFunction.add_apply, twistPow_apply_of_ne_zero z (f + g) hn0,
      twistPow_apply_of_ne_zero z f hn0, twistPow_apply_of_ne_zero z g hn0,
      ArithmeticFunction.add_apply, Complex.ofReal_add, add_mul]

theorem twistPow_sub (z : ℂ) (f g : ArithmeticFunction ℝ) :
    twistPow z (f - g) = twistPow z f - twistPow z g := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · change twistPow z (f - g) n = twistPow z f n - twistPow z g n
    rw [twistPow_apply_of_ne_zero z (f - g) hn0,
      twistPow_apply_of_ne_zero z f hn0, twistPow_apply_of_ne_zero z g hn0]
    change ((f n - g n : ℝ) : ℂ) * (n : ℂ) ^ z = _
    rw [Complex.ofReal_sub, sub_mul]

private lemma hasDerivAt_ofReal_cpow {x : ℝ} (hx : 0 < x) (z : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ z) (z * (x : ℂ) ^ (z - 1)) x := by
  have hxc : (x : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hx))
  simpa using (hasStrictDerivAt_cpow_const hxc (c := z)).hasDerivAt.comp_ofReal

/-- **Uniform `O_s(1)` Euler–Maclaurin bound on `∑_{1 ≤ b ≤ M} b^{s - 1} - M^s / s` for
`0 < Re s < 1`:** obtained via two applications of the real-interval mean value inequality on
`[b - 1, b]`. -/
theorem exists_norm_sum_cpow_sub_div_le {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M →
      ‖(∑ b ∈ Finset.Icc 1 M, (b : ℂ) ^ (s - 1)) - (M : ℂ) ^ s / s‖ ≤ C := by
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hs0; linarith
  have hp : 1 < 2 - s.re := by linarith
  have hsum : Summable (fun k : ℕ => ((k : ℝ) ^ (2 - s.re))⁻¹) :=
    (Real.summable_nat_rpow_inv).mpr hp
  refine ⟨‖(1 : ℂ) - 1 / s‖ + ‖s - 1‖ * ∑' k : ℕ, ((k : ℝ) ^ (2 - s.re))⁻¹, by
    refine add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) ?_)
    exact tsum_nonneg fun k => by positivity, fun M hM => ?_⟩
  have hstep_bound :
      ∀ b : ℕ, 2 ≤ b →
        ‖((b : ℂ) ^ s - ((b - 1 : ℕ) : ℂ) ^ s) / s - (b : ℂ) ^ (s - 1)‖ ≤
          ‖s - 1‖ * (((b - 1 : ℕ) : ℝ) ^ (2 - s.re))⁻¹ := by
    intro b hb2
    set a : ℝ := ((b - 1 : ℕ) : ℝ)
    have ha_pos : 0 < a := by
      dsimp only [a]
      exact_mod_cast (by omega : 0 < b - 1)
    have hab_eq : a + 1 = (b : ℝ) := by
      dsimp only [a]
      rw [Nat.cast_sub (by omega : 1 ≤ b)]
      norm_num
    have hderiv_diff :
        ∀ t ∈ Set.Icc a (b : ℝ),
          ‖(t : ℂ) ^ (s - 1) - ((b : ℝ) : ℂ) ^ (s - 1)‖ ≤
            ‖s - 1‖ * (a ^ (2 - s.re))⁻¹ := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
      have hsub_conv : Convex ℝ (Set.Icc t (b : ℝ)) := convex_Icc t (b : ℝ)
      have hderiv_h :
          ∀ u ∈ Set.Icc t (b : ℝ),
            HasDerivWithinAt (fun u : ℝ => (u : ℂ) ^ (s - 1))
              ((s - 1) * (u : ℂ) ^ ((s - 1) - 1)) (Set.Icc t (b : ℝ)) u := fun u hu =>
        (hasDerivAt_ofReal_cpow (lt_of_lt_of_le ht_pos hu.1) (s - 1)).hasDerivWithinAt
      have hbound_h :
          ∀ u ∈ Set.Icc t (b : ℝ),
            ‖(s - 1) * (u : ℂ) ^ ((s - 1) - 1)‖ ≤ ‖s - 1‖ * (a ^ (2 - s.re))⁻¹ := by
        intro u hu
        have hu_ge_a : a ≤ u := le_trans ht.1 hu.1
        have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu_ge_a
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
        have hre_eq : ((s - 1) - 1).re = -(2 - s.re) := by
          simp only [Complex.sub_re, Complex.one_re]; ring
        rw [hre_eq, Real.rpow_neg hu_pos.le]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact inv_anti₀ (Real.rpow_pos_of_pos ha_pos _)
          (Real.rpow_le_rpow ha_pos.le hu_ge_a (by linarith))
      have hmvt1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_h hbound_h hsub_conv
        (Set.left_mem_Icc.mpr ht.2) (Set.right_mem_Icc.mpr ht.2)
      rw [norm_sub_rev] at hmvt1
      have hlen : ‖(b : ℝ) - t‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
        linarith [ht.1, hab_eq]
      calc ‖(t : ℂ) ^ (s - 1) - ((b : ℝ) : ℂ) ^ (s - 1)‖
          ≤ (‖s - 1‖ * (a ^ (2 - s.re))⁻¹) * ‖(b : ℝ) - t‖ := hmvt1
        _ ≤ (‖s - 1‖ * (a ^ (2 - s.re))⁻¹) * 1 :=
            mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = ‖s - 1‖ * (a ^ (2 - s.re))⁻¹ := mul_one _
    set g : ℝ → ℂ := fun t => (t : ℂ) ^ s / s - (t : ℂ) * ((b : ℝ) : ℂ) ^ (s - 1)
    have hderiv_g :
        ∀ t ∈ Set.Icc a (b : ℝ),
          HasDerivWithinAt g ((t : ℂ) ^ (s - 1) - ((b : ℝ) : ℂ) ^ (s - 1))
            (Set.Icc a (b : ℝ)) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ s / s) ((t : ℂ) ^ (s - 1)) t := by
        have hd := (hasDerivAt_ofReal_cpow ht_pos s).div_const s
        have hcancel : s * (t : ℂ) ^ (s - 1) / s = (t : ℂ) ^ (s - 1) :=
          mul_div_cancel_left₀ _ hs_ne
        rwa [hcancel] at hd
      have h2 : HasDerivAt (fun u : ℝ => (u : ℂ) * ((b : ℝ) : ℂ) ^ (s - 1))
          (((b : ℝ) : ℂ) ^ (s - 1)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (((b : ℝ) : ℂ) ^ (s - 1))
      exact (h1.sub h2).hasDerivWithinAt
    have hab_le : a ≤ (b : ℝ) := by linarith
    have hmvt2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_g hderiv_diff
      (convex_Icc a (b : ℝ)) (Set.left_mem_Icc.mpr hab_le) (Set.right_mem_Icc.mpr hab_le)
    have hgb_sub : g (b : ℝ) - g a =
        ((b : ℂ) ^ s - ((b - 1 : ℕ) : ℂ) ^ s) / s - (b : ℂ) ^ (s - 1) := by
      dsimp only [g, a]
      have hcast_a : (((b - 1 : ℕ) : ℝ) : ℂ) = ((b - 1 : ℕ) : ℂ) := by norm_cast
      have hcast_b : ((b : ℝ) : ℂ) = (b : ℂ) := by norm_cast
      have hdiff_c : (b : ℂ) - ((b - 1 : ℕ) : ℂ) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ b)]
        ring
      rw [hcast_a, hcast_b]
      calc (b : ℂ) ^ s / s - (b : ℂ) * (b : ℂ) ^ (s - 1) -
              (((b - 1 : ℕ) : ℂ) ^ s / s - ((b - 1 : ℕ) : ℂ) * (b : ℂ) ^ (s - 1))
          = ((b : ℂ) ^ s - ((b - 1 : ℕ) : ℂ) ^ s) / s -
              ((b : ℂ) - ((b - 1 : ℕ) : ℂ)) * (b : ℂ) ^ (s - 1) := by ring
        _ = ((b : ℂ) ^ s - ((b - 1 : ℕ) : ℂ) ^ s) / s - (b : ℂ) ^ (s - 1) := by
            rw [hdiff_c, one_mul]
    have hba_len : ‖(b : ℝ) - a‖ = 1 := by
      rw [Real.norm_eq_abs, show (b : ℝ) - a = 1 by linarith, abs_one]
    rw [hgb_sub, hba_len, mul_one] at hmvt2
    exact hmvt2
  have htele :
      (∑ b ∈ Finset.Icc 1 M, (b : ℂ) ^ (s - 1)) - (M : ℂ) ^ s / s =
        ((1 : ℂ) - 1 / s) -
          ∑ b ∈ Finset.Icc 2 M,
            (((b : ℂ) ^ s - ((b - 1 : ℕ) : ℂ) ^ s) / s - (b : ℂ) ^ (s - 1)) := by
    clear hstep_bound
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      have hsplit1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsplit2 : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit1, Finset.sum_insert (by simp), hsplit2, Finset.sum_insert (by simp)]
      have hsub_m : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hsub_m]
      linear_combination ih
  rw [htele]
  have hsum_le :
      ‖∑ b ∈ Finset.Icc 2 M,
          (((b : ℂ) ^ s - ((b - 1 : ℕ) : ℂ) ^ s) / s - (b : ℂ) ^ (s - 1))‖ ≤
        ‖s - 1‖ * ∑' k : ℕ, ((k : ℝ) ^ (2 - s.re))⁻¹ := by
    calc ‖∑ b ∈ Finset.Icc 2 M,
            (((b : ℂ) ^ s - ((b - 1 : ℕ) : ℂ) ^ s) / s - (b : ℂ) ^ (s - 1))‖
        ≤ ∑ b ∈ Finset.Icc 2 M,
            ‖((b : ℂ) ^ s - ((b - 1 : ℕ) : ℂ) ^ s) / s - (b : ℂ) ^ (s - 1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ b ∈ Finset.Icc 2 M, ‖s - 1‖ * (((b - 1 : ℕ) : ℝ) ^ (2 - s.re))⁻¹ :=
          Finset.sum_le_sum fun b hb => hstep_bound b (Finset.mem_Icc.mp hb).1
      _ = ‖s - 1‖ * ∑ b ∈ Finset.Icc 2 M, (((b - 1 : ℕ) : ℝ) ^ (2 - s.re))⁻¹ := by
          rw [← Finset.mul_sum]
      _ = ‖s - 1‖ * ∑ k ∈ Finset.Icc 1 (M - 1), ((k : ℝ) ^ (2 - s.re))⁻¹ := by
          congr 1
          refine Finset.sum_nbij' (fun b => b - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
          · intro b hb; obtain ⟨h2, hM'⟩ := Finset.mem_Icc.mp hb
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro k hk; obtain ⟨h1, hM'⟩ := Finset.mem_Icc.mp hk
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro b hb; have := (Finset.mem_Icc.mp hb).1; omega
          · intro k _; omega
          · intro _ _; rfl
      _ ≤ ‖s - 1‖ * ∑' k : ℕ, ((k : ℝ) ^ (2 - s.re))⁻¹ :=
          mul_le_mul_of_nonneg_left
            (hsum.sum_le_tsum _ fun k _ => by positivity)
            (norm_nonneg _)
  linarith [norm_sub_le ((1 : ℂ) - 1 / s)
    (∑ b ∈ Finset.Icc 2 M, (((b : ℂ) ^ s - ((b - 1 : ℕ) : ℂ) ^ s) / s - (b : ℂ) ^ (s - 1))),
    hsum_le]

private lemma exists_norm_sum_cpow_le_rpow {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M →
      ‖∑ b ∈ Finset.Icc 1 M, (b : ℂ) ^ (s - 1)‖ ≤ C * (M : ℝ) ^ s.re := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_norm_sum_cpow_sub_div_le hs0 hs1
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr (by
    intro h0; rw [h0, Complex.zero_re] at hs0; linarith)
  refine ⟨C₀ + 1 / ‖s‖, by positivity, fun M hM => ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ s.re :=
    Real.one_le_rpow (by exact_mod_cast hM) hs0.le
  have hmain : ‖(M : ℂ) ^ s / s‖ = (1 / ‖s‖) * (M : ℝ) ^ s.re := by
    rw [norm_div, show (M : ℂ) = ((M : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hM_pos]
    ring
  calc ‖∑ b ∈ Finset.Icc 1 M, (b : ℂ) ^ (s - 1)‖
      = ‖((∑ b ∈ Finset.Icc 1 M, (b : ℂ) ^ (s - 1)) - (M : ℂ) ^ s / s) + (M : ℂ) ^ s / s‖ := by
        ring_nf
    _ ≤ ‖(∑ b ∈ Finset.Icc 1 M, (b : ℂ) ^ (s - 1)) - (M : ℂ) ^ s / s‖ + ‖(M : ℂ) ^ s / s‖ :=
        norm_add_le _ _
    _ ≤ C₀ + (1 / ‖s‖) * (M : ℝ) ^ s.re := by
        rw [hmain]; linarith [hbound M hM]
    _ ≤ C₀ * (M : ℝ) ^ s.re + (1 / ‖s‖) * (M : ℝ) ^ s.re := by
        nlinarith
    _ = (C₀ + 1 / ‖s‖) * (M : ℝ) ^ s.re := by ring

/-- Weighted divisor partial sum `D_s(Y) = ∑_{1 ≤ n ≤ Y} d(n) n^{s - 1}`. -/
def divisorPowSum (Y : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 Y, (n.divisors.card : ℂ) * (n : ℂ) ^ (s - 1)

/-- **Weighted divisor summatory bound (`0 < Re s < 1`):**
`‖D_s(Y) - Y^s log Y / s‖ ≤ C · Y^{Re s}` uniformly for all `Y ≥ 1`. -/
theorem exists_norm_divisorPowSum_sub_le {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℕ, 1 ≤ Y →
      ‖divisorPowSum Y s - (Y : ℂ) ^ s * (Real.log (Y : ℝ) : ℂ) / s‖ ≤ C * (Y : ℝ) ^ s.re := by
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hs0; linarith
  have hs_norm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
  obtain ⟨C₁, hC₁, hpow_sub⟩ := exists_norm_sum_cpow_sub_div_le hs0 hs1
  obtain ⟨C₂, hC₂, hpow_le⟩ := exists_norm_sum_cpow_le_rpow hs0 hs1
  obtain ⟨C₃, hC₃, hpow_re_le⟩ := exists_norm_sum_cpow_le_rpow (s := (s.re : ℂ))
    (by simpa using hs0) (by simpa using hs1)
  set errFn : ℕ → ℝ := fun Y =>
    ‖divisorPowSum Y s - (Y : ℂ) ^ s * (Real.log (Y : ℝ) : ℂ) / s‖
  set B_small : ℝ := ∑ Y ∈ Finset.Icc 1 3, errFn Y
  have hB_small_nn : 0 ≤ B_small :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  set C_big : ℝ :=
    C₂ ^ 2 + 2 * C₁ * C₃ + (2 : ℝ) ^ (2 - s.re) +
      (1 / ‖s‖) * (2 * |Real.eulerMascheroniConstant| + 4)
  refine ⟨B_small + C_big, by positivity, fun Y hY => ?_⟩
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hY_rpow_ge1 : (1 : ℝ) ≤ (Y : ℝ) ^ s.re := Real.one_le_rpow hY_ge1 hs0.le
  by_cases hY3 : Y ≤ 3
  · have hmem : Y ∈ Finset.Icc 1 3 := Finset.mem_Icc.mpr ⟨hY, hY3⟩
    have hle_B : errFn Y ≤ B_small :=
      Finset.single_le_sum (f := errFn) (fun _ _ => norm_nonneg _) hmem
    have hC_big_nn : 0 ≤ C_big := by positivity
    dsimp only [errFn] at hle_B
    nlinarith
  · have hY4 : 4 ≤ Y := by omega
    set m : ℕ := Nat.sqrt Y
    have hm2 : 2 ≤ m := Nat.le_sqrt.mpr (by omega : 2 * 2 ≤ Y)
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hm_sq_le : (m : ℝ) * (m : ℝ) ≤ (Y : ℝ) := by exact_mod_cast Nat.sqrt_le Y
    have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt (Y : ℝ) := by
      rw [← Real.sqrt_mul_self hm_pos.le]
      exact Real.sqrt_le_sqrt hm_sq_le
    have hm_rpow_le : (m : ℝ) ^ s.re ≤ (Y : ℝ) ^ (s.re / 2) := by
      calc (m : ℝ) ^ s.re ≤ (Real.sqrt (Y : ℝ)) ^ s.re :=
            Real.rpow_le_rpow hm_pos.le hm_le_sqrt hs0.le
        _ = ((Y : ℝ) ^ (1 / 2 : ℝ)) ^ s.re := by rw [Real.sqrt_eq_rpow]
        _ = (Y : ℝ) ^ (s.re / 2) := by rw [← Real.rpow_mul hY_pos.le]; ring_nf
    have hm_rpow_le_Y : (m : ℝ) ^ s.re ≤ (Y : ℝ) ^ s.re :=
      hm_rpow_le.trans (Real.rpow_le_rpow_of_exponent_le hY_ge1 (by linarith))
    have hm_rpow_sq_le : ((m : ℝ) ^ s.re) ^ 2 ≤ (Y : ℝ) ^ s.re := by
      calc ((m : ℝ) ^ s.re) ^ 2 ≤ ((Y : ℝ) ^ (s.re / 2)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hm_rpow_le 2
        _ = (Y : ℝ) ^ (s.re / 2 * 2) := (Real.rpow_mul_natCast hY_pos.le (s.re / 2) 2).symm
        _ = (Y : ℝ) ^ s.re := by ring_nf
    have hdiv_hyp :
        divisorPowSum Y s =
          2 * (∑ a ∈ Finset.Icc 1 m, (a : ℂ) ^ (s - 1) *
                ∑ b ∈ Finset.Icc 1 (Y / a), (b : ℂ) ^ (s - 1)) -
            (∑ a ∈ Finset.Icc 1 m, (a : ℂ) ^ (s - 1)) ^ 2 := by
      unfold divisorPowSum
      set fz : ArithmeticFunction ℂ := twistPow (s - 1) (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
      have hfz_apply : ∀ {k : ℕ}, 1 ≤ k → fz k = (k : ℂ) ^ (s - 1) := by
        intro k hk
        dsimp only [fz]
        rw [twistPow_apply_of_ne_zero (s - 1) _ (by omega)]
        simp [ArithmeticFunction.zeta_apply, show k ≠ 0 by omega]
      have hlhs :
          (∑ n ∈ Finset.Icc 1 Y, (n.divisors.card : ℂ) * (n : ℂ) ^ (s - 1)) =
            ∑ n ∈ Finset.Icc 1 Y, (fz * fz) n := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        dsimp only [fz]
        rw [← twistPow_mul, twistPow_apply_of_ne_zero _ _ (by omega)]
        congr 1
        have hzz :
            ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
              (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n = (n.divisors.card : ℝ) := by
          rw [ArithmeticFunction.coe_zeta_mul_apply]
          have h1 : (∑ x ∈ n.divisors, (ArithmeticFunction.zeta : ArithmeticFunction ℝ) x) =
              ∑ _x ∈ n.divisors, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hx0 : x ≠ 0 := (Nat.pos_of_mem_divisors hx).ne'
            simp [ArithmeticFunction.zeta_apply, hx0]
          rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hzz.symm
      rw [hlhs, sum_Icc_mul_hyperbola fz fz Y]
      have hstrip :
          (∑ a ∈ Finset.Icc 1 m, fz a * ∑ b ∈ Finset.Icc 1 (Y / a), fz b) =
            ∑ a ∈ Finset.Icc 1 m, (a : ℂ) ^ (s - 1) *
              ∑ b ∈ Finset.Icc 1 (Y / a), (b : ℂ) ^ (s - 1) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [hfz_apply (Finset.mem_Icc.mp ha).1]
        congr 1
        exact Finset.sum_congr rfl fun b hb => hfz_apply (Finset.mem_Icc.mp hb).1
      have hhead_m :
          (∑ a ∈ Finset.Icc 1 m, fz a) = ∑ a ∈ Finset.Icc 1 m, (a : ℂ) ^ (s - 1) :=
        Finset.sum_congr rfl fun a ha => hfz_apply (Finset.mem_Icc.mp ha).1
      dsimp only [m] at hstrip hhead_m ⊢
      rw [hstrip, hhead_m]
      ring
    have hfloor_cpow :
        ∀ a ∈ Finset.Icc 1 m,
          ‖((Y / a : ℕ) : ℂ) ^ s - (((Y : ℝ) / (a : ℝ) : ℝ) : ℂ) ^ s‖ ≤
            ‖s‖ * (2 : ℝ) ^ (1 - s.re) * ((Y : ℝ) / (a : ℝ)) ^ (s.re - 1) := by
      intro a ha
      obtain ⟨ha1, ham⟩ := Finset.mem_Icc.mp ha
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
      have hYa_ge2 : (2 : ℝ) ≤ (Y : ℝ) / (a : ℝ) := by
        rw [le_div_iff₀ ha_pos]
        have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        have hamR : (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast ham
        nlinarith
      set q : ℝ := ((Y / a : ℕ) : ℝ)
      set r : ℝ := (Y : ℝ) / (a : ℝ)
      have hqr_le : q ≤ r := by
        dsimp only [q, r]
        rw [le_div_iff₀ ha_pos]
        exact_mod_cast Nat.div_mul_le_self Y a
      have hr_sub_q : r - q ≤ 1 := by
        have hr_le : r ≤ q + 1 := by
          dsimp only [q, r]
          rw [div_le_iff₀ ha_pos]
          have hlt : Y < (Y / a + 1) * a := by
            rw [mul_comm]; exact Nat.lt_mul_div_succ Y (by omega)
          exact_mod_cast hlt.le
        linarith
      have hq_ge_half : r / 2 ≤ q := by linarith
      have hq_pos : 0 < q := by linarith
      have hderiv_f :
          ∀ u ∈ Set.Icc q r,
            HasDerivWithinAt (fun u : ℝ => (u : ℂ) ^ s) (s * (u : ℂ) ^ (s - 1))
              (Set.Icc q r) u := fun u hu =>
        (hasDerivAt_ofReal_cpow (lt_of_lt_of_le hq_pos hu.1) s).hasDerivWithinAt
      have hbound_f :
          ∀ u ∈ Set.Icc q r,
            ‖s * (u : ℂ) ^ (s - 1)‖ ≤ ‖s‖ * (2 : ℝ) ^ (1 - s.re) * r ^ (s.re - 1) := by
        intro u hu
        have hu_pos : 0 < u := lt_of_lt_of_le hq_pos hu.1
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
        have hre : (s - 1).re = -(1 - s.re) := by simp only [Complex.sub_re, Complex.one_re]; ring
        rw [hre]
        have hr_half_pos : 0 < r / 2 := by linarith
        have hu_ge_half : r / 2 ≤ u := le_trans hq_ge_half hu.1
        have hrpow_le : u ^ (-(1 - s.re)) ≤ (r / 2) ^ (-(1 - s.re)) := by
          rw [Real.rpow_neg hu_pos.le, Real.rpow_neg hr_half_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hr_half_pos _)
            (Real.rpow_le_rpow hr_half_pos.le hu_ge_half (by linarith))
        have hsplit_half : (r / 2) ^ (-(1 - s.re)) = (2 : ℝ) ^ (1 - s.re) * r ^ (s.re - 1) := by
          have hr_pos : 0 < r := by linarith
          rw [div_eq_mul_inv, Real.mul_rpow hr_pos.le (by norm_num),
            show ((2 : ℝ)⁻¹) ^ (-(1 - s.re)) = (2 : ℝ) ^ (1 - s.re) by
              rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv],
            show -(1 - s.re) = s.re - 1 by ring]
          ring
        rw [hsplit_half] at hrpow_le
        calc ‖s‖ * u ^ (-(1 - s.re))
            ≤ ‖s‖ * ((2 : ℝ) ^ (1 - s.re) * r ^ (s.re - 1)) :=
              mul_le_mul_of_nonneg_left hrpow_le (norm_nonneg _)
          _ = ‖s‖ * (2 : ℝ) ^ (1 - s.re) * r ^ (s.re - 1) := by ring
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_f hbound_f
        (convex_Icc q r) (Set.left_mem_Icc.mpr hqr_le) (Set.right_mem_Icc.mpr hqr_le)
      rw [norm_sub_rev] at hmvt
      have hcast_q : ((q : ℝ) : ℂ) = ((Y / a : ℕ) : ℂ) := by dsimp only [q]; norm_cast
      rw [hcast_q] at hmvt
      have hlen : ‖r - q‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hqr_le)]; exact hr_sub_q
      calc ‖((Y / a : ℕ) : ℂ) ^ s - (r : ℂ) ^ s‖
          ≤ (‖s‖ * (2 : ℝ) ^ (1 - s.re) * r ^ (s.re - 1)) * ‖r - q‖ := hmvt
        _ ≤ (‖s‖ * (2 : ℝ) ^ (1 - s.re) * r ^ (s.re - 1)) * 1 :=
            mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = ‖s‖ * (2 : ℝ) ^ (1 - s.re) * r ^ (s.re - 1) := mul_one _
    set S_m : ℂ := ∑ a ∈ Finset.Icc 1 m, (a : ℂ) ^ (s - 1)
    set E_em : ℂ :=
      2 * ∑ a ∈ Finset.Icc 1 m, (a : ℂ) ^ (s - 1) *
        ((∑ b ∈ Finset.Icc 1 (Y / a), (b : ℂ) ^ (s - 1)) - ((Y / a : ℕ) : ℂ) ^ s / s)
    set E_fl : ℂ :=
      (2 / s) * ∑ a ∈ Finset.Icc 1 m, (a : ℂ) ^ (s - 1) *
        (((Y / a : ℕ) : ℂ) ^ s - (((Y : ℝ) / (a : ℝ) : ℝ) : ℂ) ^ s)
    set E_harm : ℂ :=
      ((Y : ℂ) ^ s / s) * ((2 * ∑ a ∈ Finset.Icc 1 m, ((a : ℝ)⁻¹ : ℝ) - Real.log (Y : ℝ) : ℝ) : ℂ)
    have hdecomp :
        divisorPowSum Y s - (Y : ℂ) ^ s * (Real.log (Y : ℝ) : ℂ) / s =
          E_em + E_fl + E_harm - S_m ^ 2 := by
      rw [hdiv_hyp]
      have hterm_id :
          ∀ a ∈ Finset.Icc 1 m,
            (a : ℂ) ^ (s - 1) * (((Y : ℝ) / (a : ℝ) : ℝ) : ℂ) ^ s =
              (Y : ℂ) ^ s * (((a : ℝ)⁻¹ : ℝ) : ℂ) := by
        intro a ha
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
        rw [real_div_cpow_eq hY_pos ha_pos s, show ((Y : ℝ) : ℂ) = (Y : ℂ) by norm_cast,
          show ((a : ℝ) : ℂ) = (a : ℂ) by norm_cast]
        have ha_neC' : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
        have hcpow_sub : (a : ℂ) ^ (s - 1) = (a : ℂ) ^ s / (a : ℂ) := by
          rw [Complex.cpow_sub _ _ ha_neC', Complex.cpow_one]
        have has_ne : (a : ℂ) ^ s ≠ 0 := by
          intro h0
          have hn := congrArg norm h0
          rw [norm_zero, show (a : ℂ) = ((a : ℝ) : ℂ) by norm_cast,
            Complex.norm_cpow_eq_rpow_re_of_pos ha_pos] at hn
          exact (Real.rpow_pos_of_pos ha_pos _).ne' hn
        rw [hcpow_sub, Complex.ofReal_inv, show ((a : ℝ) : ℂ) = (a : ℂ) by norm_cast]
        field_simp [ha_neC', has_ne]
      dsimp only [E_em, E_fl, E_harm, S_m]
      have hsum_main :
          (2 / s) * (∑ a ∈ Finset.Icc 1 m, (a : ℂ) ^ (s - 1) * (((Y : ℝ) / (a : ℝ) : ℝ) : ℂ) ^ s) =
            ((Y : ℂ) ^ s / s) * ((2 * ∑ a ∈ Finset.Icc 1 m, (a : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [Finset.sum_congr rfl hterm_id, ← Finset.mul_sum, Complex.ofReal_mul,
          Complex.ofReal_ofNat, Complex.ofReal_sum]
        ring
      have hlin :
          2 * (∑ a ∈ Finset.Icc 1 m, (a : ℂ) ^ (s - 1) *
                ∑ b ∈ Finset.Icc 1 (Y / a), (b : ℂ) ^ (s - 1)) =
            2 * (∑ a ∈ Finset.Icc 1 m, (a : ℂ) ^ (s - 1) *
                  ((∑ b ∈ Finset.Icc 1 (Y / a), (b : ℂ) ^ (s - 1)) - ((Y / a : ℕ) : ℂ) ^ s / s)) +
              (2 / s) * (∑ a ∈ Finset.Icc 1 m, (a : ℂ) ^ (s - 1) *
                  (((Y / a : ℕ) : ℂ) ^ s - (((Y : ℝ) / (a : ℝ) : ℝ) : ℂ) ^ s)) +
              (2 / s) * (∑ a ∈ Finset.Icc 1 m, (a : ℂ) ^ (s - 1) *
                  (((Y : ℝ) / (a : ℝ) : ℝ) : ℂ) ^ s) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        field_simp [hs_ne]
        ring
      rw [hlin, hsum_main, Complex.ofReal_sub]
      ring
    have hSm_sq_bound : ‖S_m ^ 2‖ ≤ C₂ ^ 2 * (Y : ℝ) ^ s.re := by
      rw [norm_pow]
      have h1 : ‖S_m‖ ≤ C₂ * (m : ℝ) ^ s.re := hpow_le m hm1
      calc ‖S_m‖ ^ 2 ≤ (C₂ * (m : ℝ) ^ s.re) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = C₂ ^ 2 * ((m : ℝ) ^ s.re) ^ 2 := by ring
        _ ≤ C₂ ^ 2 * (Y : ℝ) ^ s.re :=
            mul_le_mul_of_nonneg_left hm_rpow_sq_le (sq_nonneg C₂)
    have hsum_ar_le : (∑ a ∈ Finset.Icc 1 m, (a : ℝ) ^ (s.re - 1)) ≤ C₃ * (Y : ℝ) ^ s.re := by
      have hreal_eq :
          (∑ a ∈ Finset.Icc 1 m, (a : ℝ) ^ (s.re - 1)) =
            ‖∑ a ∈ Finset.Icc 1 m, (a : ℂ) ^ ((s.re : ℂ) - 1)‖ := by
        have hcast :
            (∑ a ∈ Finset.Icc 1 m, (a : ℂ) ^ ((s.re : ℂ) - 1)) =
              ((∑ a ∈ Finset.Icc 1 m, (a : ℝ) ^ (s.re - 1) : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
          rw [show (a : ℂ) = ((a : ℝ) : ℂ) by norm_cast,
            show (s.re : ℂ) - 1 = ((s.re - 1 : ℝ) : ℂ) by push_cast; ring,
            Complex.ofReal_cpow ha_pos.le]
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg
          (Finset.sum_nonneg fun a _ => Real.rpow_nonneg (Nat.cast_nonneg a) _)]
      have hre_self : ((s.re : ℂ)).re = s.re := Complex.ofReal_re _
      rw [hreal_eq]
      have hle_m := hpow_re_le m hm1
      rw [hre_self] at hle_m
      exact hle_m.trans (mul_le_mul_of_nonneg_left hm_rpow_le_Y hC₃)
    have hE_em_bound : ‖E_em‖ ≤ 2 * C₁ * C₃ * (Y : ℝ) ^ s.re := by
      dsimp only [E_em]
      rw [norm_mul, Complex.norm_ofNat]
      have hinner :
          ‖∑ a ∈ Finset.Icc 1 m, (a : ℂ) ^ (s - 1) *
              ((∑ b ∈ Finset.Icc 1 (Y / a), (b : ℂ) ^ (s - 1)) - ((Y / a : ℕ) : ℂ) ^ s / s)‖ ≤
            ∑ a ∈ Finset.Icc 1 m, (a : ℝ) ^ (s.re - 1) * C₁ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
        obtain ⟨ha1, ham⟩ := Finset.mem_Icc.mp ha
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
        have hYa_ge1 : 1 ≤ Y / a := by
          rw [Nat.le_div_iff_mul_le (by omega)]
          calc 1 * a = a := one_mul a
            _ ≤ m := ham
            _ ≤ m * m := Nat.le_mul_self m
            _ ≤ Y := Nat.sqrt_le Y
        rw [norm_mul, show (a : ℂ) = ((a : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos ha_pos,
          show (s - 1).re = s.re - 1 by simp]
        exact mul_le_mul_of_nonneg_left (hpow_sub (Y / a) hYa_ge1) (by positivity)
      calc 2 * ‖∑ a ∈ Finset.Icc 1 m, (a : ℂ) ^ (s - 1) *
              ((∑ b ∈ Finset.Icc 1 (Y / a), (b : ℂ) ^ (s - 1)) - ((Y / a : ℕ) : ℂ) ^ s / s)‖
          ≤ 2 * (∑ a ∈ Finset.Icc 1 m, (a : ℝ) ^ (s.re - 1) * C₁) :=
            mul_le_mul_of_nonneg_left hinner zero_le_two
        _ = 2 * C₁ * (∑ a ∈ Finset.Icc 1 m, (a : ℝ) ^ (s.re - 1)) := by
            rw [← Finset.sum_mul]; ring
        _ ≤ 2 * C₁ * (C₃ * (Y : ℝ) ^ s.re) :=
            mul_le_mul_of_nonneg_left hsum_ar_le (by positivity)
        _ = 2 * C₁ * C₃ * (Y : ℝ) ^ s.re := by ring
    have hE_fl_bound : ‖E_fl‖ ≤ (2 : ℝ) ^ (2 - s.re) * (Y : ℝ) ^ s.re := by
      dsimp only [E_fl]
      rw [norm_mul, norm_div, Complex.norm_ofNat]
      have hinner :
          ‖∑ a ∈ Finset.Icc 1 m, (a : ℂ) ^ (s - 1) *
              (((Y / a : ℕ) : ℂ) ^ s - (((Y : ℝ) / (a : ℝ) : ℝ) : ℂ) ^ s)‖ ≤
            ∑ _a ∈ Finset.Icc 1 m, ‖s‖ * (2 : ℝ) ^ (1 - s.re) * (Y : ℝ) ^ (s.re - 1) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
        obtain ⟨ha1, _⟩ := Finset.mem_Icc.mp ha
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
        rw [norm_mul, show (a : ℂ) = ((a : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos ha_pos,
          show (s - 1).re = s.re - 1 by simp]
        have hfl := hfloor_cpow a ha
        have hcancel :
            (a : ℝ) ^ (s.re - 1) * ((Y : ℝ) / (a : ℝ)) ^ (s.re - 1) = (Y : ℝ) ^ (s.re - 1) := by
          rw [← Real.mul_rpow ha_pos.le (by positivity), mul_div_cancel₀ _ ha_pos.ne']
        calc (a : ℝ) ^ (s.re - 1) * ‖((Y / a : ℕ) : ℂ) ^ s - (((Y : ℝ) / (a : ℝ) : ℝ) : ℂ) ^ s‖
            ≤ (a : ℝ) ^ (s.re - 1) * (‖s‖ * (2 : ℝ) ^ (1 - s.re) * ((Y : ℝ) / (a : ℝ)) ^ (s.re - 1)) :=
              mul_le_mul_of_nonneg_left hfl (by positivity)
          _ = ‖s‖ * (2 : ℝ) ^ (1 - s.re) * ((a : ℝ) ^ (s.re - 1) * ((Y : ℝ) / (a : ℝ)) ^ (s.re - 1)) := by
              ring
          _ = ‖s‖ * (2 : ℝ) ^ (1 - s.re) * (Y : ℝ) ^ (s.re - 1) := by rw [hcancel]
      have hmY_le : (m : ℝ) * (Y : ℝ) ^ (s.re - 1) ≤ (Y : ℝ) ^ s.re := by
        calc (m : ℝ) * (Y : ℝ) ^ (s.re - 1)
            ≤ (Y : ℝ) ^ (1 / 2 : ℝ) * (Y : ℝ) ^ (s.re - 1) := by
              rw [← Real.sqrt_eq_rpow]
              exact mul_le_mul_of_nonneg_right hm_le_sqrt (by positivity)
          _ = (Y : ℝ) ^ (s.re - 1 / 2) := by
              rw [← Real.rpow_add hY_pos]; ring_nf
          _ ≤ (Y : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hY_ge1 (by linarith)
      have h2pow : 2 * (2 : ℝ) ^ (1 - s.re) = (2 : ℝ) ^ (2 - s.re) := by
        calc (2 : ℝ) * (2 : ℝ) ^ (1 - s.re)
            = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 - s.re) := by rw [Real.rpow_one]
          _ = (2 : ℝ) ^ ((1 : ℝ) + (1 - s.re)) := (Real.rpow_add zero_lt_two 1 (1 - s.re)).symm
          _ = (2 : ℝ) ^ (2 - s.re) := by ring_nf
      calc (2 / ‖s‖) * ‖∑ a ∈ Finset.Icc 1 m, (a : ℂ) ^ (s - 1) *
              (((Y / a : ℕ) : ℂ) ^ s - (((Y : ℝ) / (a : ℝ) : ℝ) : ℂ) ^ s)‖
          ≤ (2 / ‖s‖) * (∑ _a ∈ Finset.Icc 1 m, ‖s‖ * (2 : ℝ) ^ (1 - s.re) * (Y : ℝ) ^ (s.re - 1)) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = (2 / ‖s‖) * ((m : ℝ) * (‖s‖ * (2 : ℝ) ^ (1 - s.re) * (Y : ℝ) ^ (s.re - 1))) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ = (2 * (2 : ℝ) ^ (1 - s.re)) * ((m : ℝ) * (Y : ℝ) ^ (s.re - 1)) := by
            field_simp [hs_norm_pos.ne']
        _ ≤ (2 : ℝ) ^ (2 - s.re) * (Y : ℝ) ^ s.re := by
            rw [h2pow]
            exact mul_le_mul_of_nonneg_left hmY_le (by positivity)
    have hE_harm_bound :
        ‖E_harm‖ ≤ (1 / ‖s‖) * (2 * |Real.eulerMascheroniConstant| + 4) * (Y : ℝ) ^ s.re := by
      dsimp only [E_harm]
      rw [norm_mul, norm_div, show (Y : ℂ) = ((Y : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos hY_pos, Complex.norm_real, Real.norm_eq_abs]
      have hhm := _root_.RHTower.abs_sum_inv_sub_log_sub_mascheroni_le m hm1
      have h1m_le : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm1) hm_pos.le
      have hlog_lo : 2 * Real.log (m : ℝ) ≤ Real.log (Y : ℝ) := by
        have hsq : Real.log ((m : ℝ) * (m : ℝ)) ≤ Real.log (Y : ℝ) :=
          Real.log_le_log (mul_pos hm_pos hm_pos) hm_sq_le
        rwa [Real.log_mul hm_pos.ne' hm_pos.ne', ← two_mul] at hsq
      have hlog_hi : Real.log (Y : ℝ) ≤ 2 * Real.log (m : ℝ) + 2 := by
        have hlt_sq : (Y : ℝ) ≤ (2 * (m : ℝ)) * (2 * (m : ℝ)) := by
          have h1 : Y < (m + 1) * (m + 1) := Nat.lt_succ_sqrt Y
          have h2 : (m + 1) * (m + 1) ≤ (2 * m) * (2 * m) :=
            Nat.mul_le_mul (by omega) (by omega)
          exact_mod_cast (h1.le.trans h2)
        have hlog2 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h2m_pos : 0 < 2 * (m : ℝ) := by positivity
        have hle1 : Real.log (Y : ℝ) ≤ Real.log ((2 * (m : ℝ)) * (2 * (m : ℝ))) :=
          Real.log_le_log hY_pos hlt_sq
        rw [Real.log_mul h2m_pos.ne' h2m_pos.ne', Real.log_mul two_ne_zero hm_pos.ne'] at hle1
        linarith
      have habs_harm :
          |2 * ∑ a ∈ Finset.Icc 1 m, (a : ℝ)⁻¹ - Real.log (Y : ℝ)| ≤
            2 * |Real.eulerMascheroniConstant| + 4 := by
        have hsplit_h :
            2 * ∑ a ∈ Finset.Icc 1 m, (a : ℝ)⁻¹ - Real.log (Y : ℝ) =
              2 * (∑ a ∈ Finset.Icc 1 m, (a : ℝ)⁻¹ - Real.log (m : ℝ) -
                Real.eulerMascheroniConstant) +
              2 * Real.eulerMascheroniConstant -
              (Real.log (Y : ℝ) - 2 * Real.log (m : ℝ)) := by ring
        rw [hsplit_h]
        have h1 : |2 * (∑ a ∈ Finset.Icc 1 m, (a : ℝ)⁻¹ - Real.log (m : ℝ) -
            Real.eulerMascheroniConstant)| ≤ 2 := by
          rw [abs_mul, abs_of_pos zero_lt_two]
          linarith
        have h2 : |2 * Real.eulerMascheroniConstant| = 2 * |Real.eulerMascheroniConstant| := by
          rw [abs_mul, abs_of_pos zero_lt_two]
        have h3 : |Real.log (Y : ℝ) - 2 * Real.log (m : ℝ)| ≤ 2 := by
          rw [abs_of_nonneg (by linarith)]; linarith
        calc |2 * (∑ a ∈ Finset.Icc 1 m, (a : ℝ)⁻¹ - Real.log (m : ℝ) -
                Real.eulerMascheroniConstant) +
              2 * Real.eulerMascheroniConstant -
              (Real.log (Y : ℝ) - 2 * Real.log (m : ℝ))|
            ≤ |2 * (∑ a ∈ Finset.Icc 1 m, (a : ℝ)⁻¹ - Real.log (m : ℝ) -
                Real.eulerMascheroniConstant) + 2 * Real.eulerMascheroniConstant| +
              |Real.log (Y : ℝ) - 2 * Real.log (m : ℝ)| := abs_sub _ _
          _ ≤ |2 * (∑ a ∈ Finset.Icc 1 m, (a : ℝ)⁻¹ - Real.log (m : ℝ) -
                Real.eulerMascheroniConstant)| + |2 * Real.eulerMascheroniConstant| +
              |Real.log (Y : ℝ) - 2 * Real.log (m : ℝ)| := by
              linarith [abs_add_le
                (2 * (∑ a ∈ Finset.Icc 1 m, (a : ℝ)⁻¹ - Real.log (m : ℝ) -
                  Real.eulerMascheroniConstant))
                (2 * Real.eulerMascheroniConstant)]
          _ ≤ 2 + 2 * |Real.eulerMascheroniConstant| + 2 := by linarith
          _ = 2 * |Real.eulerMascheroniConstant| + 4 := by ring
      calc (Y : ℝ) ^ s.re / ‖s‖ * |2 * ∑ a ∈ Finset.Icc 1 m, (a : ℝ)⁻¹ - Real.log (Y : ℝ)|
          ≤ (Y : ℝ) ^ s.re / ‖s‖ * (2 * |Real.eulerMascheroniConstant| + 4) :=
            mul_le_mul_of_nonneg_left habs_harm (by positivity)
        _ = (1 / ‖s‖) * (2 * |Real.eulerMascheroniConstant| + 4) * (Y : ℝ) ^ s.re := by ring
    rw [hdecomp]
    have htri :
        ‖E_em + E_fl + E_harm - S_m ^ 2‖ ≤ ‖E_em‖ + ‖E_fl‖ + ‖E_harm‖ + ‖S_m ^ 2‖ := by
      calc ‖E_em + E_fl + E_harm - S_m ^ 2‖
          ≤ ‖E_em + E_fl + E_harm‖ + ‖S_m ^ 2‖ := norm_sub_le _ _
        _ ≤ ‖E_em + E_fl‖ + ‖E_harm‖ + ‖S_m ^ 2‖ := by linarith [norm_add_le (E_em + E_fl) E_harm]
        _ ≤ ‖E_em‖ + ‖E_fl‖ + ‖E_harm‖ + ‖S_m ^ 2‖ := by linarith [norm_add_le E_em E_fl]
    calc ‖E_em + E_fl + E_harm - S_m ^ 2‖
        ≤ C_big * (Y : ℝ) ^ s.re := by
          dsimp only [C_big]
          linarith [htri, hE_em_bound, hE_fl_bound, hE_harm_bound, hSm_sq_bound]
      _ ≤ (B_small + C_big) * (Y : ℝ) ^ s.re := by nlinarith

private lemma tendsto_floor_div_nat {q : ℕ} (hq : 1 ≤ q) :
    Tendsto (fun X : ℕ => ((X / q : ℕ) : ℝ) / (X : ℝ)) atTop (𝓝 ((1 : ℝ) / (q : ℝ))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun X : ℕ => (1 : ℝ) / (q : ℝ) - 1 / (X : ℝ))
    (h := fun _X : ℕ => (1 : ℝ) / (q : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  · filter_upwards [eventually_ge_atTop 1] with X hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    have hlt : (X : ℝ) < (((X / q : ℕ) : ℝ) + 1) * (q : ℝ) := by
      have h1 : X < (X / q + 1) * q := by rw [mul_comm]; exact Nat.lt_mul_div_succ X hq
      exact_mod_cast h1
    have h2 : (X : ℝ) / (q : ℝ) - 1 ≤ ((X / q : ℕ) : ℝ) := by
      have h3 : (X : ℝ) / (q : ℝ) ≤ ((X / q : ℕ) : ℝ) + 1 := (div_le_iff₀ hq_pos).mpr hlt.le
      linarith
    have hdivX : ((X : ℝ) / (q : ℝ) - 1) / (X : ℝ) ≤ ((X / q : ℕ) : ℝ) / (X : ℝ) :=
      div_le_div_of_nonneg_right h2 hX_pos.le
    have hrew : ((X : ℝ) / (q : ℝ) - 1) / (X : ℝ) = (1 : ℝ) / (q : ℝ) - 1 / (X : ℝ) := by
      field_simp [hX_pos.ne', hq_pos.ne']
    rwa [hrew] at hdivX
  · filter_upwards [eventually_ge_atTop 1] with X hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    rw [div_le_iff₀ hX_pos]
    have hle : ((X / q : ℕ) : ℝ) * (q : ℝ) ≤ (X : ℝ) := by
      have h1 : X / q * q ≤ X := Nat.div_mul_le_self X q
      exact_mod_cast h1
    rw [one_div_mul_eq_div, le_div_iff₀ hq_pos]
    exact hle

private lemma tendsto_log_floor_div_log {q : ℕ} (hq : 1 ≤ q) :
    Tendsto (fun X : ℕ => Real.log ((X / q : ℕ) : ℝ) / Real.log (X : ℝ)) atTop (𝓝 1) := by
  have hlog_top : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun X : ℕ => 1 - Real.log (2 * (q : ℝ)) / Real.log (X : ℝ))
    (h := fun _X : ℕ => (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog_top)
  · filter_upwards [eventually_ge_atTop (max 3 (2 * q))] with X hX
    have hX3 : 3 ≤ X := le_trans (le_max_left _ _) hX
    have hX2q : 2 * q ≤ X := le_trans (le_max_right _ _) hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hXq_ge : (X : ℝ) / (2 * (q : ℝ)) ≤ ((X / q : ℕ) : ℝ) := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
      rw [div_le_iff₀ h2q_pos]
      have hlt : X < (X / q + 1) * q := by rw [mul_comm]; exact Nat.lt_mul_div_succ X hq
      have hXq1 : 1 ≤ X / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
      have h1R : (1 : ℝ) ≤ ((X / q : ℕ) : ℝ) := by exact_mod_cast hXq1
      have hltR : (X : ℝ) ≤ (((X / q : ℕ) : ℝ) + 1) * (q : ℝ) := by exact_mod_cast hlt.le
      nlinarith
    have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      positivity
    have hlog_ge :
        Real.log (X : ℝ) - Real.log (2 * (q : ℝ)) ≤ Real.log ((X / q : ℕ) : ℝ) := by
      rw [← Real.log_div hX_pos.ne' h2q_pos.ne']
      exact Real.log_le_log (div_pos hX_pos h2q_pos) hXq_ge
    rw [sub_div' hlogX_pos.ne', one_mul, div_le_div_iff_of_pos_right hlogX_pos]
    exact hlog_ge
  · filter_upwards [eventually_ge_atTop (max 3 q)] with X hX
    have hX3 : 3 ≤ X := le_trans (le_max_left _ _) hX
    have hXq : q ≤ X := le_trans (le_max_right _ _) hX
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hXq1 : 1 ≤ X / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
    rw [div_le_one hlogX_pos]
    exact Real.log_le_log (by exact_mod_cast hXq1) (by exact_mod_cast Nat.div_le_self X q)

private lemma tendsto_divisorPowSum_floor_div
    {q : ℕ} (hq : 1 ≤ q) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Tendsto
      (fun X : ℕ =>
        (q : ℂ) ^ (s - 1) * divisorPowSum (X / q) s /
          ((X : ℂ) ^ s * (Real.log (X : ℝ) : ℂ)))
      atTop (𝓝 (1 / ((q : ℂ) * s))) := by
  have hs_ne : s ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hs0; linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_neC : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  obtain ⟨C, hC, hdiv_sub⟩ := exists_norm_divisorPowSum_sub_le hs0 hs1
  have hrem_zero :
      Tendsto
        (fun X : ℕ =>
          (q : ℂ) ^ (s - 1) *
            (divisorPowSum (X / q) s -
              ((X / q : ℕ) : ℂ) ^ s * (Real.log ((X / q : ℕ) : ℝ) : ℂ) / s) /
            ((X : ℂ) ^ s * (Real.log (X : ℝ) : ℂ)))
        atTop (𝓝 0) := by
    have hlog_inv : Tendsto (fun X : ℕ => ‖(q : ℂ) ^ (s - 1)‖ * C / Real.log (X : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm' ?_ hlog_inv
    filter_upwards [eventually_ge_atTop (max 3 q)] with X hX
    have hX3 : 3 ≤ X := le_trans (le_max_left _ _) hX
    have hXq : q ≤ X := le_trans (le_max_right _ _) hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hXq1 : 1 ≤ X / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
    rw [norm_div, norm_mul, norm_mul, show (X : ℂ) = ((X : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, Complex.norm_real,
      Real.norm_of_nonneg hlogX_pos.le]
    have hXrpow_pos : 0 < (X : ℝ) ^ s.re := Real.rpow_pos_of_pos hX_pos _
    have hnum_le :
        ‖divisorPowSum (X / q) s -
            ((X / q : ℕ) : ℂ) ^ s * (Real.log ((X / q : ℕ) : ℝ) : ℂ) / s‖ ≤
          C * (X : ℝ) ^ s.re := by
      refine (hdiv_sub (X / q) hXq1).trans (mul_le_mul_of_nonneg_left ?_ hC)
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.div_le_self X q) hs0.le
    calc ‖(q : ℂ) ^ (s - 1)‖ *
            ‖divisorPowSum (X / q) s -
              ((X / q : ℕ) : ℂ) ^ s * (Real.log ((X / q : ℕ) : ℝ) : ℂ) / s‖ /
            ((X : ℝ) ^ s.re * Real.log (X : ℝ))
        ≤ ‖(q : ℂ) ^ (s - 1)‖ * (C * (X : ℝ) ^ s.re) /
            ((X : ℝ) ^ s.re * Real.log (X : ℝ)) := by
          gcongr
      _ = ‖(q : ℂ) ^ (s - 1)‖ * C / Real.log (X : ℝ) := by
          field_simp [hXrpow_pos.ne', hlogX_pos.ne']
  have hmain_lim :
      Tendsto
        (fun X : ℕ =>
          ((q : ℂ) ^ (s - 1) / s) *
            ((((X / q : ℕ) : ℝ) / (X : ℝ) : ℝ) : ℂ) ^ s *
            ((Real.log ((X / q : ℕ) : ℝ) / Real.log (X : ℝ) : ℝ) : ℂ))
        atTop (𝓝 (1 / ((q : ℂ) * s))) := by
    have h1q_pos : (0 : ℝ) < (1 : ℝ) / (q : ℝ) := by positivity
    have hcont_cpow : ContinuousAt (fun t : ℝ => (t : ℂ) ^ s) ((1 : ℝ) / (q : ℝ)) :=
      (hasDerivAt_ofReal_cpow h1q_pos s).continuousAt
    have hcpow_lim :
        Tendsto (fun X : ℕ => ((((X / q : ℕ) : ℝ) / (X : ℝ) : ℝ) : ℂ) ^ s)
          atTop (𝓝 ((((1 : ℝ) / (q : ℝ) : ℝ) : ℂ) ^ s)) :=
      hcont_cpow.tendsto.comp (tendsto_floor_div_nat hq)
    have hlog_lim :
        Tendsto (fun X : ℕ => ((Real.log ((X / q : ℕ) : ℝ) / Real.log (X : ℝ) : ℝ) : ℂ))
          atTop (𝓝 ((1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_log_floor_div_log hq)
    have hprod :=
      ((tendsto_const_nhds (x := (q : ℂ) ^ (s - 1) / s)).mul hcpow_lim).mul hlog_lim
    have hlim_eq :
        ((q : ℂ) ^ (s - 1) / s) * ((((1 : ℝ) / (q : ℝ) : ℝ) : ℂ) ^ s) * ((1 : ℝ) : ℂ) =
          1 / ((q : ℂ) * s) := by
      rw [Complex.ofReal_one, mul_one, real_div_cpow_eq zero_lt_one hq_pos s,
        Complex.ofReal_one, Complex.one_cpow, show ((q : ℝ) : ℂ) = (q : ℂ) by norm_cast,
        Complex.cpow_sub _ _ hq_neC, Complex.cpow_one]
      have hqs_ne : (q : ℂ) ^ s ≠ 0 := by
        intro h0
        have hn := congrArg norm h0
        rw [norm_zero, show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hq_pos] at hn
        exact (Real.rpow_pos_of_pos hq_pos _).ne' hn
      field_simp [hq_neC, hs_ne, hqs_ne]
    rwa [hlim_eq] at hprod
  have hsum_lim := hmain_lim.add hrem_zero
  rw [add_zero] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (max 3 q)] with X hX
  have hX3 : 3 ≤ X := le_trans (le_max_left _ _) hX
  have hXq : q ≤ X := le_trans (le_max_right _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hXq_pos : (0 : ℝ) < ((X / q : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ X / q from (Nat.le_div_iff_mul_le hq).mpr (by omega))
  have hXs_ne : (X : ℂ) ^ s ≠ 0 := by
    intro h0
    have hn := congrArg norm h0
    rw [norm_zero, show (X : ℂ) = ((X : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hX_pos] at hn
    exact (Real.rpow_pos_of_pos hX_pos _).ne' hn
  have hlogC_ne : (Real.log (X : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogX_pos.ne'
  rw [real_div_cpow_eq hXq_pos hX_pos s,
    show (((X / q : ℕ) : ℝ) : ℂ) = ((X / q : ℕ) : ℂ) by norm_cast,
    show ((X : ℝ) : ℂ) = (X : ℂ) by norm_cast, Complex.ofReal_div]
  field_simp [hs_ne, hXs_ne, hlogC_ne]
  ring

/-- Core sharp-cutoff symmetric Vaughan bilinear sequence `typeIIShort U * typeIIShort V`. -/
def coreVaughanDualBilinear (U V : ℕ) : ArithmeticFunction ℝ :=
  _root_.RHTower.Sieve.typeIIShort U * _root_.RHTower.Sieve.typeIIShort V

/-- Core parity-cleared sharp-cutoff Vaughan bilinear sequence. -/
def coreParityBilinear (U V : ℕ) (k : ℕ) : ℝ :=
  coreVaughanDualBilinear U V k - if 2 ∣ k then coreVaughanDualBilinear U V (k / 2) else 0

private lemma tendsto_coreVaughanDualBilinear_powSum_div
    (U V : ℕ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Tendsto
      (fun X : ℕ =>
        (∑ m ∈ Finset.Icc 1 X, (coreVaughanDualBilinear U V m : ℂ) * (m : ℂ) ^ (s - 1)) /
          ((X : ℂ) ^ s * (Real.log (X : ℝ) : ℂ)))
      atTop (𝓝 (((harmonicMoebiusPartial U * harmonicMoebiusPartial V : ℝ) : ℂ) / s)) := by
  set μU : ArithmeticFunction ℝ :=
    _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) U
  set μV : ArithmeticFunction ℝ :=
    _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V
  set ζR : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hexpand :
      coreVaughanDualBilinear U V =
        (1 : ArithmeticFunction ℝ) - μU * ζR - μV * ζR + μU * (μV * (ζR * ζR)) := by
    unfold coreVaughanDualBilinear _root_.RHTower.Sieve.typeIIShort
    dsimp only [μU, μV, ζR]
    ring
  have hlog_top : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hterm1 :
      Tendsto
        (fun X : ℕ =>
          (∑ m ∈ Finset.Icc 1 X, twistPow (s - 1) (1 : ArithmeticFunction ℝ) m) /
            ((X : ℂ) ^ s * (Real.log (X : ℝ) : ℂ)))
        atTop (𝓝 0) := by
    have hmaj : Tendsto (fun X : ℕ => (1 : ℝ) / Real.log (X : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_top
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop 3] with X hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hXrpow_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ s.re :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) hs0.le
    have hsum1 : (∑ m ∈ Finset.Icc 1 X, twistPow (s - 1) (1 : ArithmeticFunction ℝ) m) = 1 := by
      rw [Finset.sum_eq_single 1]
      · simp [twistPow_apply_of_ne_zero]
      · intro m hm hm1
        have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
        simp [twistPow_apply_of_ne_zero, hm0, hm1]
      · intro hnot
        exact False.elim (hnot (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
    rw [hsum1, norm_div, norm_one, norm_mul, show (X : ℂ) = ((X : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, Complex.norm_real,
      Real.norm_of_nonneg hlogX_pos.le]
    exact div_le_div_of_nonneg_left zero_le_one hlogX_pos (by nlinarith)
  have hsingle :
      ∀ W : ℕ,
        Tendsto
          (fun X : ℕ =>
            (∑ m ∈ Finset.Icc 1 X,
              twistPow (s - 1)
                (_root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) W * ζR) m) /
              ((X : ℂ) ^ s * (Real.log (X : ℝ) : ℂ)))
          atTop (𝓝 0) := by
    intro W
    obtain ⟨C₂, hC₂, hpow_le⟩ := exists_norm_sum_cpow_le_rpow hs0 hs1
    set B_W : ℝ := ∑ d ∈ Finset.Icc 1 W, ‖(ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (s - 1)‖ * C₂
    have hmaj : Tendsto (fun X : ℕ => B_W / Real.log (X : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_top
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop (max 3 (W + 1))] with X hX
    have hX3 : 3 ≤ X := le_trans (le_max_left _ _) hX
    have hXW : W + 1 ≤ X := le_trans (le_max_right _ _) hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hXrpow_pos : 0 < (X : ℝ) ^ s.re := Real.rpow_pos_of_pos hX_pos _
    rw [twistPow_mul, _root_.RHTower.sum_Icc_mul_apply]
    have htrimW :
        (∑ d ∈ Finset.Icc 1 X,
            twistPow (s - 1)
              (_root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) W) d *
              ∑ b ∈ Finset.Icc 1 (X / d), twistPow (s - 1) ζR b) =
          ∑ d ∈ Finset.Icc 1 W,
            (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (s - 1) *
              ∑ b ∈ Finset.Icc 1 (X / d), (b : ℂ) ^ (s - 1) := by
      rw [← Finset.sum_subset (s₁ := Finset.Icc 1 W) (s₂ := Finset.Icc 1 X)
        (fun d hd => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1, le_trans (Finset.mem_Icc.mp hd).2 (by omega)⟩)]
      · refine Finset.sum_congr rfl fun d hd => ?_
        obtain ⟨hd1, hdW⟩ := Finset.mem_Icc.mp hd
        rw [twistPow_apply_of_ne_zero _ _ (by omega), _root_.RHTower.Sieve.truncAF_apply,
          if_pos hdW]
        congr 1
        refine Finset.sum_congr rfl fun b hb => ?_
        have hb0 : b ≠ 0 := by have := (Finset.mem_Icc.mp hb).1; omega
        simp [twistPow_apply_of_ne_zero, hb0, ζR, ArithmeticFunction.zeta_apply]
      · intro d hdX hnotW
        obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hdX
        have hWd : ¬ d ≤ W := fun hle => hnotW (Finset.mem_Icc.mpr ⟨hd1, hle⟩)
        rw [twistPow_apply_of_ne_zero _ _ (by omega), _root_.RHTower.Sieve.truncAF_apply,
          if_neg hWd]
        simp
    rw [htrimW, norm_div, norm_mul, show (X : ℂ) = ((X : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, Complex.norm_real,
      Real.norm_of_nonneg hlogX_pos.le]
    have hnum :
        ‖∑ d ∈ Finset.Icc 1 W,
            (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (s - 1) *
              ∑ b ∈ Finset.Icc 1 (X / d), (b : ℂ) ^ (s - 1)‖ ≤ B_W * (X : ℝ) ^ s.re := by
      dsimp only [B_W]
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
      obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
      have hXd1 : 1 ≤ X / d := (Nat.le_div_iff_mul_le hd1).mpr (by omega)
      rw [norm_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (hpow_le (X / d) hXd1).trans (mul_le_mul_of_nonneg_left ?_ hC₂)
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.div_le_self X d) hs0.le
    calc ‖∑ d ∈ Finset.Icc 1 W,
            (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (s - 1) *
              ∑ b ∈ Finset.Icc 1 (X / d), (b : ℂ) ^ (s - 1)‖ /
            ((X : ℝ) ^ s.re * Real.log (X : ℝ))
        ≤ (B_W * (X : ℝ) ^ s.re) / ((X : ℝ) ^ s.re * Real.log (X : ℝ)) := by gcongr
      _ = B_W / Real.log (X : ℝ) := by field_simp [hXrpow_pos.ne', hlogX_pos.ne']
  have hdouble :
      Tendsto
        (fun X : ℕ =>
          (∑ m ∈ Finset.Icc 1 X, twistPow (s - 1) (μU * (μV * (ζR * ζR))) m) /
            ((X : ℂ) ^ s * (Real.log (X : ℝ) : ℂ)))
        atTop (𝓝 (((harmonicMoebiusPartial U * harmonicMoebiusPartial V : ℝ) : ℂ) / s)) := by
    have hgrid :
        Tendsto
          (fun X : ℕ =>
            ∑ d₁ ∈ Finset.Icc 1 U, ∑ d₂ ∈ Finset.Icc 1 V,
              (ArithmeticFunction.moebius d₁ : ℂ) * (ArithmeticFunction.moebius d₂ : ℂ) *
                (((d₁ * d₂ : ℕ) : ℂ) ^ (s - 1) * divisorPowSum (X / (d₁ * d₂)) s /
                  ((X : ℂ) ^ s * (Real.log (X : ℝ) : ℂ))))
          atTop
          (𝓝 (∑ d₁ ∈ Finset.Icc 1 U, ∑ d₂ ∈ Finset.Icc 1 V,
              (ArithmeticFunction.moebius d₁ : ℂ) * (ArithmeticFunction.moebius d₂ : ℂ) *
                (1 / (((d₁ * d₂ : ℕ) : ℂ) * s)))) := by
      refine tendsto_finsetSum _ fun d₁ hd₁ => tendsto_finsetSum _ fun d₂ hd₂ => ?_
      have hd₁1 : 1 ≤ d₁ := (Finset.mem_Icc.mp hd₁).1
      have hd₂1 : 1 ≤ d₂ := (Finset.mem_Icc.mp hd₂).1
      exact tendsto_const_nhds.mul
        (tendsto_divisorPowSum_floor_div (Nat.mul_pos hd₁1 hd₂1) hs0 hs1)
    have htarget_eq :
        (∑ d₁ ∈ Finset.Icc 1 U, ∑ d₂ ∈ Finset.Icc 1 V,
            (ArithmeticFunction.moebius d₁ : ℂ) * (ArithmeticFunction.moebius d₂ : ℂ) *
              (1 / (((d₁ * d₂ : ℕ) : ℂ) * s))) =
          ((harmonicMoebiusPartial U * harmonicMoebiusPartial V : ℝ) : ℂ) / s := by
      unfold harmonicMoebiusPartial
      rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum, div_eq_mul_inv,
        Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      push_cast
      ring
    rw [htarget_eq] at hgrid
    refine hgrid.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 ((U + 1) * (V + 1)))] with X hX
    have hX_big : (U + 1) * (V + 1) ≤ X := le_trans (le_max_right _ _) hX
    have hU_lt_X : U ≤ X := le_trans (by nlinarith) hX_big
    rw [twistPow_mul, twistPow_mul, _root_.RHTower.sum_Icc_mul_apply]
    have hzz_eq :
        ∀ Y : ℕ, (∑ n ∈ Finset.Icc 1 Y, twistPow (s - 1) (ζR * ζR) n) = divisorPowSum Y s := by
      intro Y
      unfold divisorPowSum
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [twistPow_apply_of_ne_zero _ _ (by omega)]
      congr 1
      have hzz : (ζR * ζR) n = (n.divisors.card : ℝ) := by
        dsimp only [ζR]
        rw [ArithmeticFunction.coe_zeta_mul_apply]
        have h1 : (∑ x ∈ n.divisors, (ArithmeticFunction.zeta : ArithmeticFunction ℝ) x) =
            ∑ _x ∈ n.divisors, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx0 : x ≠ 0 := (Nat.pos_of_mem_divisors hx).ne'
          simp [ArithmeticFunction.zeta_apply, hx0]
        rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hzz
    have houter :
        (∑ d₁ ∈ Finset.Icc 1 X,
            twistPow (s - 1) μU d₁ *
              ∑ m ∈ Finset.Icc 1 (X / d₁), (twistPow (s - 1) μV * twistPow (s - 1) (ζR * ζR)) m) =
          ∑ d₁ ∈ Finset.Icc 1 U,
            (ArithmeticFunction.moebius d₁ : ℂ) * (d₁ : ℂ) ^ (s - 1) *
              ∑ d₂ ∈ Finset.Icc 1 V,
                (ArithmeticFunction.moebius d₂ : ℂ) * (d₂ : ℂ) ^ (s - 1) *
                  divisorPowSum (X / (d₁ * d₂)) s := by
      rw [← Finset.sum_subset (s₁ := Finset.Icc 1 U) (s₂ := Finset.Icc 1 X)
        (fun d₁ hd₁ => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd₁).1, le_trans (Finset.mem_Icc.mp hd₁).2 hU_lt_X⟩)]
      · refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
        obtain ⟨hd₁1, hd₁U⟩ := Finset.mem_Icc.mp hd₁
        rw [twistPow_apply_of_ne_zero _ _ (by omega)]
        dsimp only [μU]
        rw [_root_.RHTower.Sieve.truncAF_apply, if_pos hd₁U]
        have hV_le_Xd1 : V ≤ X / d₁ := by
          rw [Nat.le_div_iff_mul_le hd₁1]
          nlinarith
        rw [_root_.RHTower.sum_Icc_mul_apply,
          ← Finset.sum_subset (s₁ := Finset.Icc 1 V) (s₂ := Finset.Icc 1 (X / d₁))
            (fun d₂ hd₂ => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd₂).1, le_trans (Finset.mem_Icc.mp hd₂).2 hV_le_Xd1⟩)]
        · simp only [ArithmeticFunction.intCoe_apply, Complex.ofReal_intCast]
          congr 1
          refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
          obtain ⟨hd₂1, hd₂V⟩ := Finset.mem_Icc.mp hd₂
          rw [twistPow_apply_of_ne_zero _ _ (by omega)]
          dsimp only [μV]
          rw [_root_.RHTower.Sieve.truncAF_apply, if_pos hd₂V, hzz_eq, Nat.div_div_eq_div_mul]
          simp
        · intro d₂ hd₂ hnotV
          obtain ⟨hd₂1, _⟩ := Finset.mem_Icc.mp hd₂
          have hVd2 : ¬ d₂ ≤ V := fun hle => hnotV (Finset.mem_Icc.mpr ⟨hd₂1, hle⟩)
          rw [twistPow_apply_of_ne_zero _ _ (by omega)]
          dsimp only [μV]
          rw [_root_.RHTower.Sieve.truncAF_apply, if_neg hVd2]
          simp
      · intro d₁ hd₁ hnotU
        obtain ⟨hd₁1, _⟩ := Finset.mem_Icc.mp hd₁
        have hUd1 : ¬ d₁ ≤ U := fun hle => hnotU (Finset.mem_Icc.mpr ⟨hd₁1, hle⟩)
        rw [twistPow_apply_of_ne_zero _ _ (by omega)]
        dsimp only [μU]
        rw [_root_.RHTower.Sieve.truncAF_apply, if_neg hUd1]
        simp
    rw [houter, Finset.sum_div]
    refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
    obtain ⟨hd₁1, _⟩ := Finset.mem_Icc.mp hd₁
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
    obtain ⟨hd₂1, _⟩ := Finset.mem_Icc.mp hd₂
    rw [nat_mul_cpow_eq hd₁1 hd₂1 (s - 1)]
    ring
  have hcomb := ((hterm1.sub (hsingle U)).sub (hsingle V)).add hdouble
  simp only [sub_zero, zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with X _
  have hsum_eq :
      (∑ m ∈ Finset.Icc 1 X, (coreVaughanDualBilinear U V m : ℂ) * (m : ℂ) ^ (s - 1)) =
        (∑ m ∈ Finset.Icc 1 X, twistPow (s - 1) (1 : ArithmeticFunction ℝ) m) -
          (∑ m ∈ Finset.Icc 1 X, twistPow (s - 1) (μU * ζR) m) -
          (∑ m ∈ Finset.Icc 1 X, twistPow (s - 1) (μV * ζR) m) +
          (∑ m ∈ Finset.Icc 1 X, twistPow (s - 1) (μU * (μV * (ζR * ζR))) m) := by
    have h1 :
        (∑ m ∈ Finset.Icc 1 X, (coreVaughanDualBilinear U V m : ℂ) * (m : ℂ) ^ (s - 1)) =
          ∑ m ∈ Finset.Icc 1 X, twistPow (s - 1) (coreVaughanDualBilinear U V) m := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
      rw [twistPow_apply_of_ne_zero _ _ hm0]
    rw [h1, hexpand, twistPow_add, twistPow_sub, twistPow_sub,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => rfl
  rw [hsum_eq]
  ring

/-- **Sharp-cutoff double-pole asymptotic of parity-cleared Vaughan bilinear sums:**
for all `U, V : ℕ` and `0 < Re s < 1`,
`(∑_{1 ≤ k ≤ K} coreParityBilinear U V k · k^{s - 1}) / (K^s log K) → (M_U(1) M_V(1)) / (2 s)`. -/
theorem tendsto_coreParityBilinear_powSum_div
    (U V : ℕ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Tendsto
      (fun K : ℕ =>
        (∑ k ∈ Finset.Icc 1 K, (coreParityBilinear U V k : ℂ) * (k : ℂ) ^ (s - 1)) /
          ((K : ℂ) ^ s * (Real.log (K : ℝ) : ℂ)))
      atTop (𝓝 (((harmonicMoebiusPartial U * harmonicMoebiusPartial V : ℝ) : ℂ) / (2 * s))) := by
  set rawSum : ℕ → ℂ := fun X =>
    ∑ m ∈ Finset.Icc 1 X, (coreVaughanDualBilinear U V m : ℂ) * (m : ℂ) ^ (s - 1)
  set limVal : ℂ := ((harmonicMoebiusPartial U * harmonicMoebiusPartial V : ℝ) : ℂ) / s
  have hR : Tendsto (fun X : ℕ => rawSum X / ((X : ℂ) ^ s * (Real.log (X : ℝ) : ℂ))) atTop (𝓝 limVal) :=
    tendsto_coreVaughanDualBilinear_powSum_div U V hs0 hs1
  have hdiv2_top : Tendsto (fun K : ℕ => K / 2) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun K hK => by omega⟩
  have hR_half :
      Tendsto
        (fun K : ℕ => rawSum (K / 2) / (((K / 2 : ℕ) : ℂ) ^ s * (Real.log ((K / 2 : ℕ) : ℝ) : ℂ)))
        atTop (𝓝 limVal) := hR.comp hdiv2_top
  have hcpow_half :
      Tendsto (fun K : ℕ => ((((K / 2 : ℕ) : ℝ) / (K : ℝ) : ℝ) : ℂ) ^ s)
        atTop (𝓝 ((((1 : ℝ) / (2 : ℝ) : ℝ) : ℂ) ^ s)) :=
    ((hasDerivAt_ofReal_cpow (by norm_num : (0 : ℝ) < (1 : ℝ) / (2 : ℝ)) s).continuousAt.tendsto).comp
      (tendsto_floor_div_nat (by omega : 1 ≤ 2))
  have hlog_half :
      Tendsto (fun K : ℕ => ((Real.log ((K / 2 : ℕ) : ℝ) / Real.log (K : ℝ) : ℝ) : ℂ))
        atTop (𝓝 ((1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_log_floor_div_log (by omega : 1 ≤ 2))
  have heven_lim :=
    (((tendsto_const_nhds (x := (2 : ℂ) ^ (s - 1))).mul hcpow_half).mul hlog_half).mul hR_half
  have hhalf_val :
      (2 : ℂ) ^ (s - 1) * ((((1 : ℝ) / (2 : ℝ) : ℝ) : ℂ) ^ s) * ((1 : ℝ) : ℂ) * limVal =
        limVal / 2 := by
    rw [Complex.ofReal_one, mul_one, real_div_cpow_eq zero_lt_one zero_lt_two s,
      Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_ofNat,
      Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_one]
    have h2s_ne : (2 : ℂ) ^ s ≠ 0 := by
      intro h0
      have hn := congrArg norm h0
      rw [norm_zero, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two] at hn
      exact (Real.rpow_pos_of_pos zero_lt_two _).ne' hn
    field_simp [h2s_ne]
  rw [hhalf_val] at heven_lim
  have hdiff := hR.sub heven_lim
  have htarget :
      limVal - limVal / 2 =
        ((harmonicMoebiusPartial U * harmonicMoebiusPartial V : ℝ) : ℂ) / (2 * s) := by
    dsimp only [limVal]; ring
  rw [htarget] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop 6] with K hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK2_pos : (0 : ℝ) < ((K / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K / 2)
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  have hlogK2_pos : 0 < Real.log ((K / 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < K / 2))
  have hparity_split :
      (∑ k ∈ Finset.Icc 1 K, (coreParityBilinear U V k : ℂ) * (k : ℂ) ^ (s - 1)) =
        rawSum K - (2 : ℂ) ^ (s - 1) * rawSum (K / 2) := by
    unfold coreParityBilinear
    dsimp only [rawSum]
    simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    have hfilter :
        (∑ k ∈ Finset.Icc 1 K,
            ((if 2 ∣ k then coreVaughanDualBilinear U V (k / 2) else 0 : ℝ) : ℂ) *
              (k : ℂ) ^ (s - 1)) =
          ∑ k ∈ (Finset.Icc 1 K).filter (fun k => 2 ∣ k),
            (coreVaughanDualBilinear U V (k / 2) : ℂ) * (k : ℂ) ^ (s - 1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    rw [hfilter]
    refine Finset.sum_nbij' (fun k => k / 2) (fun m => 2 * m) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨hk1, hkK⟩, h2k⟩ := hk
      have hk2_pos : 1 ≤ k / 2 := by
        rcases h2k with ⟨m, rfl⟩
        have hm1 : 1 ≤ m := by omega
        rwa [Nat.mul_div_right m zero_lt_two]
      exact Finset.mem_Icc.mpr ⟨hk2_pos, Nat.div_le_div_right hkK⟩
    · intro m hm
      obtain ⟨hm1, hmK2⟩ := Finset.mem_Icc.mp hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, le_trans (Nat.mul_le_mul_left 2 hmK2) (Nat.mul_div_le K 2)⟩, ⟨m, rfl⟩⟩
    · intro k hk
      rw [Finset.mem_filter] at hk
      exact Nat.mul_div_cancel' hk.2
    · intro m _; exact Nat.mul_div_right m zero_lt_two
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨hk1, _⟩, h2k⟩ := hk
      have hk2_1 : 1 ≤ k / 2 := by
        rcases h2k with ⟨m, rfl⟩
        have hm1 : 1 ≤ m := by omega
        rwa [Nat.mul_div_right m zero_lt_two]
      have hk_eq : k = 2 * (k / 2) := (Nat.mul_div_cancel' h2k).symm
      conv_lhs => rw [show (k : ℂ) = ((2 * (k / 2) : ℕ) : ℂ) by rw [← hk_eq]]
      rw [nat_mul_cpow_eq (by omega) hk2_1 (s - 1)]
      ring
  rw [hparity_split, sub_div]
  congr 1
  have hKs_ne : (K : ℂ) ^ s ≠ 0 := by
    intro h0; have hn := congrArg norm h0
    rw [norm_zero, show (K : ℂ) = ((K : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hK_pos] at hn
    exact (Real.rpow_pos_of_pos hK_pos _).ne' hn
  have hK2s_ne : ((K / 2 : ℕ) : ℂ) ^ s ≠ 0 := by
    intro h0; have hn := congrArg norm h0
    rw [norm_zero, show ((K / 2 : ℕ) : ℂ) = (((K / 2 : ℕ) : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hK2_pos] at hn
    exact (Real.rpow_pos_of_pos hK2_pos _).ne' hn
  have hlogK_ne : (Real.log (K : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogK_pos.ne'
  have hlogK2_ne : (Real.log ((K / 2 : ℕ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogK2_pos.ne'
  rw [real_div_cpow_eq hK2_pos hK_pos s,
    show (((K / 2 : ℕ) : ℝ) : ℂ) = ((K / 2 : ℕ) : ℂ) by norm_cast,
    show ((K : ℝ) : ℂ) = (K : ℂ) by norm_cast, Complex.ofReal_div]
  field_simp [hKs_ne, hK2s_ne, hlogK_ne, hlogK2_ne]

/-- **Unconditional norm divergence of sharp-cutoff parity-cleared Vaughan bilinear sums:**
because `harmonicMoebiusPartial U ≠ 0` and `harmonicMoebiusPartial V ≠ 0` for all `U, V ≥ 1` by
Bertrand's postulate, `‖∑_{1 ≤ k ≤ K} coreParityBilinear U V k · k^{s - 1}‖ → +∞` as `K → ∞` at
every strip point `0 < Re s < 1`. -/
theorem tendsto_norm_coreParityBilinear_powSum_atTop
    {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Tendsto
      (fun K : ℕ => ‖∑ k ∈ Finset.Icc 1 K, (coreParityBilinear U V k : ℂ) * (k : ℂ) ^ (s - 1)‖)
      atTop atTop := by
  have hs_ne : s ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hs0; linarith
  set limHalf : ℂ := ((harmonicMoebiusPartial U * harmonicMoebiusPartial V : ℝ) : ℂ) / (2 * s)
  have hL_ne : limHalf ≠ 0 := by
    dsimp only [limHalf]
    refine div_ne_zero ?_ (mul_ne_zero two_ne_zero hs_ne)
    exact Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (harmonicMoebiusPartial_ne_zero hU) (harmonicMoebiusPartial_ne_zero hV))
  have hL_pos : 0 < ‖limHalf‖ := norm_pos_iff.mpr hL_ne
  have hnorm_lim :
      Tendsto
        (fun K : ℕ =>
          ‖(∑ k ∈ Finset.Icc 1 K, (coreParityBilinear U V k : ℂ) * (k : ℂ) ^ (s - 1)) /
            ((K : ℂ) ^ s * (Real.log (K : ℝ) : ℂ))‖)
        atTop (𝓝 ‖limHalf‖) :=
    (tendsto_coreParityBilinear_powSum_div U V hs0 hs1).norm
  have hev_half :
      ∀ᶠ K : ℕ in atTop,
        ‖limHalf‖ / 2 ≤
          ‖(∑ k ∈ Finset.Icc 1 K, (coreParityBilinear U V k : ℂ) * (k : ℂ) ^ (s - 1)) /
            ((K : ℂ) ^ s * (Real.log (K : ℝ) : ℂ))‖ :=
    hnorm_lim.eventually (le_mem_nhds (by linarith [hL_pos] : ‖limHalf‖ / 2 < ‖limHalf‖))
  have hscale_top :
      Tendsto (fun K : ℕ => (‖limHalf‖ / 2) * ((K : ℝ) ^ s.re * Real.log (K : ℝ))) atTop atTop := by
    have hrpow_top : Tendsto (fun K : ℕ => (K : ℝ) ^ s.re) atTop atTop :=
      (tendsto_rpow_atTop hs0).comp tendsto_natCast_atTop_atTop
    have hlog_top : Tendsto (fun K : ℕ => Real.log (K : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact Filter.Tendsto.const_mul_atTop (by positivity) (hrpow_top.atTop_mul_atTop₀ hlog_top)
  refine tendsto_atTop_mono' atTop ?_ hscale_top
  filter_upwards [hev_half, eventually_ge_atTop 3] with K hK_ge hK3
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  have hdenom_norm :
      ‖(K : ℂ) ^ s * (Real.log (K : ℝ) : ℂ)‖ = (K : ℝ) ^ s.re * Real.log (K : ℝ) := by
    rw [norm_mul, show (K : ℂ) = ((K : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hK_pos, Complex.norm_real,
      Real.norm_of_nonneg hlogK_pos.le]
  have hK_ge' :
      ‖limHalf‖ / 2 ≤
        ‖∑ k ∈ Finset.Icc 1 K, (coreParityBilinear U V k : ℂ) * (k : ℂ) ^ (s - 1)‖ /
          ((K : ℝ) ^ s.re * Real.log (K : ℝ)) := by
    rwa [norm_div (∑ k ∈ Finset.Icc 1 K, (coreParityBilinear U V k : ℂ) * (k : ℂ) ^ (s - 1)),
      hdenom_norm] at hK_ge
  exact (le_div_iff₀ (by positivity)).mp hK_ge'

/-! ### Part 3: Explicit `[1, 4U]` Barban–Vehov Pole-Cleared Bilinearization (`Re w > 1/2`) -/

/-- Dyadic-pair harmonic window sum `H_U = ∑_{U < d ≤ 4U} 1 / d`. -/
def harmonicTailWindow (U : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc (U + 1) (4 * U), (1 : ℝ) / (d : ℝ)

/-- For every `U ≥ 1`, `1 ≤ harmonicTailWindow U` (`U` terms `≥ 1/(2U)` plus `2U` terms `≥ 1/(4U)`). -/
theorem one_le_harmonicTailWindow {U : ℕ} (hU : 1 ≤ U) :
    1 ≤ harmonicTailWindow U := by
  unfold harmonicTailWindow
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have hunion :
      Finset.Icc (U + 1) (2 * U) ∪ Finset.Icc (2 * U + 1) (4 * U) =
        Finset.Icc (U + 1) (4 * U) := by
    ext d; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc (U + 1) (2 * U)) (Finset.Icc (2 * U + 1) (4 * U)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    have := (Finset.mem_Icc.mp hd1).2
    have := (Finset.mem_Icc.mp hd2).1
    omega
  rw [← hunion, Finset.sum_union hdisj]
  have h1 : (1 / 2 : ℝ) ≤ ∑ d ∈ Finset.Icc (U + 1) (2 * U), (1 : ℝ) / (d : ℝ) := by
    calc (1 / 2 : ℝ) = (U : ℝ) * ((1 : ℝ) / (2 * (U : ℝ))) := by field_simp [hU_pos.ne']
      _ = ∑ _d ∈ Finset.Icc (U + 1) (2 * U), (1 : ℝ) / (2 * (U : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, show 2 * U + 1 - (U + 1) = U by omega, nsmul_eq_mul]
      _ ≤ ∑ d ∈ Finset.Icc (U + 1) (2 * U), (1 : ℝ) / (d : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          obtain ⟨hd_lo, hd_hi⟩ := Finset.mem_Icc.mp hd
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
          exact one_div_le_one_div_of_le hd_pos (by exact_mod_cast hd_hi)
  have h2 : (1 / 2 : ℝ) ≤ ∑ d ∈ Finset.Icc (2 * U + 1) (4 * U), (1 : ℝ) / (d : ℝ) := by
    calc (1 / 2 : ℝ) = (2 * (U : ℝ)) * ((1 : ℝ) / (4 * (U : ℝ))) := by
          field_simp [hU_pos.ne']; ring
      _ = ∑ _d ∈ Finset.Icc (2 * U + 1) (4 * U), (1 : ℝ) / (4 * (U : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, show 4 * U + 1 - (2 * U + 1) = 2 * U by omega,
            nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      _ ≤ ∑ d ∈ Finset.Icc (2 * U + 1) (4 * U), (1 : ℝ) / (d : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          obtain ⟨hd_lo, hd_hi⟩ := Finset.mem_Icc.mp hd
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
          exact one_div_le_one_div_of_le hd_pos (by exact_mod_cast hd_hi)
  linarith

/-- Explicit `[1, 4U]` Barban–Vehov pole-cleared Möbius weight: equals `μ(d)` on `1 ≤ d ≤ U`,
`-M_U(1) / H_U` on `U < d ≤ 4U`, and `0` outside `[1, 4U]`. -/
def poleClearedMoebius (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d =>
    if d = 0 then 0
    else if d ≤ U then (ArithmeticFunction.moebius d : ℝ)
    else if d ≤ 4 * U then -harmonicMoebiusPartial U / harmonicTailWindow U
    else 0, if_pos rfl⟩

theorem poleClearedMoebius_apply_of_le {U d : ℕ} (hd1 : 1 ≤ d) (hdU : d ≤ U) :
    poleClearedMoebius U d = (ArithmeticFunction.moebius d : ℝ) := by
  change (if d = 0 then 0 else if d ≤ U then _ else _) = _
  rw [if_neg (by omega), if_pos hdU]

theorem poleClearedMoebius_apply_window {U d : ℕ} (hdU : U < d) (hd4U : d ≤ 4 * U) :
    poleClearedMoebius U d = -harmonicMoebiusPartial U / harmonicTailWindow U := by
  change (if d = 0 then 0 else if d ≤ U then _ else if d ≤ 4 * U then _ else 0) = _
  rw [if_neg (by omega), if_neg (by omega), if_pos hd4U]

theorem poleClearedMoebius_eq_zero_of_gt {U d : ℕ} (hd : 4 * U < d) :
    poleClearedMoebius U d = 0 := by
  change (if d = 0 then 0 else if d ≤ U then _ else if d ≤ 4 * U then _ else 0) = 0
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · rw [if_neg hd0, if_neg (by omega), if_neg (by omega)]

/-- Uniform unit bound `|poleClearedMoebius U d| ≤ 1` for all `U, d : ℕ`. -/
theorem abs_poleClearedMoebius_le_one (U d : ℕ) :
    |poleClearedMoebius U d| ≤ 1 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · by_cases hdU : d ≤ U
    · rw [poleClearedMoebius_apply_of_le (by omega) hdU]
      exact abs_moebius_cast_le_one d
    · by_cases hd4U : d ≤ 4 * U
      · have hU1 : 1 ≤ U := by omega
        rw [poleClearedMoebius_apply_window (by omega) hd4U, abs_div, abs_neg]
        have hH : 1 ≤ harmonicTailWindow U := one_le_harmonicTailWindow hU1
        have hH_pos : 0 < harmonicTailWindow U := by linarith
        rw [abs_of_pos hH_pos, div_le_one hH_pos]
        exact (abs_harmonicMoebiusPartial_le_one U).trans hH
      · rw [poleClearedMoebius_eq_zero_of_gt (by omega), abs_zero]
        exact zero_le_one

/-- **Exact residue annihilation at `w = 1`:**
`∑_{1 ≤ d ≤ 4U} poleClearedMoebius U d / d = 0` for every `U ≥ 1`. -/
theorem sum_poleClearedMoebius_div_eq_zero {U : ℕ} (hU : 1 ≤ U) :
    (∑ d ∈ Finset.Icc 1 (4 * U), poleClearedMoebius U d / (d : ℝ)) = 0 := by
  have hunion : Finset.Icc 1 U ∪ Finset.Icc (U + 1) (4 * U) = Finset.Icc 1 (4 * U) := by
    ext d; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 U) (Finset.Icc (U + 1) (4 * U)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    have := (Finset.mem_Icc.mp hd1).2
    have := (Finset.mem_Icc.mp hd2).1
    omega
  rw [← hunion, Finset.sum_union hdisj]
  have hhead :
      (∑ d ∈ Finset.Icc 1 U, poleClearedMoebius U d / (d : ℝ)) = harmonicMoebiusPartial U := by
    unfold harmonicMoebiusPartial
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
    rw [poleClearedMoebius_apply_of_le hd1 hdU]
  have htail :
      (∑ d ∈ Finset.Icc (U + 1) (4 * U), poleClearedMoebius U d / (d : ℝ)) =
        -harmonicMoebiusPartial U := by
    have hH_ne : harmonicTailWindow U ≠ 0 := by linarith [one_le_harmonicTailWindow hU]
    calc (∑ d ∈ Finset.Icc (U + 1) (4 * U), poleClearedMoebius U d / (d : ℝ))
        = ∑ d ∈ Finset.Icc (U + 1) (4 * U),
            (-harmonicMoebiusPartial U / harmonicTailWindow U) * ((1 : ℝ) / (d : ℝ)) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          obtain ⟨hd_lo, hd_hi⟩ := Finset.mem_Icc.mp hd
          rw [poleClearedMoebius_apply_window (by omega) hd_hi]
          ring
      _ = (-harmonicMoebiusPartial U / harmonicTailWindow U) * harmonicTailWindow U := by
          unfold harmonicTailWindow
          rw [← Finset.mul_sum]
      _ = -harmonicMoebiusPartial U := div_mul_cancel₀ _ hH_ne
  rw [hhead, htail, add_neg_cancel]

/-- Pole-cleared Vaughan short factor `τ̃_U = δ_1 - 1 * μ̃_U`. -/
def poleClearedTypeIIShort (U : ℕ) : ArithmeticFunction ℝ :=
  (1 : ArithmeticFunction ℝ) - (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * poleClearedMoebius U

/-- **Exact sub-horizon annihilation preserved:** `poleClearedTypeIIShort U n = 0` for `1 ≤ n ≤ U`. -/
theorem poleClearedTypeIIShort_eq_zero_of_le {U n : ℕ} (hn1 : 1 ≤ n) (hnU : n ≤ U) :
    poleClearedTypeIIShort U n = 0 := by
  change (1 : ArithmeticFunction ℝ) n -
    ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * poleClearedMoebius U) n = 0
  rw [ArithmeticFunction.coe_zeta_mul_apply]
  have hdiv_eq :
      (∑ d ∈ n.divisors, poleClearedMoebius U d) =
        ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hdn : d ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
    exact poleClearedMoebius_apply_of_le hd1 (le_trans hdn hnU)
  rw [hdiv_eq]
  have hzm :
      ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) n = (1 : ArithmeticFunction ℝ) n := by
    rw [mul_comm, ArithmeticFunction.coe_moebius_mul_coe_zeta]
  rw [ArithmeticFunction.coe_zeta_mul_apply] at hzm
  simp only [ArithmeticFunction.intCoe_apply] at hzm
  linarith

/-- Divisor upper bound `|poleClearedTypeIIShort U n| ≤ 2 d(n)` for all `n ≥ 1`. -/
theorem abs_poleClearedTypeIIShort_le_two_mul_divisors {U n : ℕ} (hn1 : 1 ≤ n) :
    |poleClearedTypeIIShort U n| ≤ 2 * (n.divisors.card : ℝ) := by
  change |(1 : ArithmeticFunction ℝ) n -
    ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * poleClearedMoebius U) n| ≤ _
  rw [ArithmeticFunction.coe_zeta_mul_apply]
  have h1_le : |(1 : ArithmeticFunction ℝ) n| ≤ (n.divisors.card : ℝ) := by
    have hcard_ge1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
      have hmem1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
      exact_mod_cast Finset.card_pos.mpr ⟨1, hmem1⟩
    rw [ArithmeticFunction.one_apply]
    split_ifs <;> simp [hcard_ge1]
  have hsum_le : |∑ d ∈ n.divisors, poleClearedMoebius U d| ≤ (n.divisors.card : ℝ) := by
    calc |∑ d ∈ n.divisors, poleClearedMoebius U d|
        ≤ ∑ d ∈ n.divisors, |poleClearedMoebius U d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) :=
          Finset.sum_le_sum fun d _ => abs_poleClearedMoebius_le_one U d
      _ = (n.divisors.card : ℝ) := by simp
  calc |(1 : ArithmeticFunction ℝ) n - ∑ d ∈ n.divisors, poleClearedMoebius U d|
      ≤ |(1 : ArithmeticFunction ℝ) n| + |∑ d ∈ n.divisors, poleClearedMoebius U d| :=
        abs_sub _ _
    _ ≤ (n.divisors.card : ℝ) + (n.divisors.card : ℝ) := add_le_add h1_le hsum_le
    _ = 2 * (n.divisors.card : ℝ) := by ring

/-- **Complete elimination of linear summatory drift:**
for every `U ≥ 1` and every `X : ℕ`, `|∑_{1 ≤ n ≤ X} poleClearedTypeIIShort U n| ≤ 4 U + 1`. -/
theorem abs_sum_poleClearedTypeIIShort_le {U : ℕ} (hU : 1 ≤ U) (X : ℕ) :
    |∑ n ∈ Finset.Icc 1 X, poleClearedTypeIIShort U n| ≤ 4 * (U : ℝ) + 1 := by
  rcases eq_or_ne X 0 with rfl | hX0
  · simp; positivity
  · have hX1 : 1 ≤ X := Nat.pos_of_ne_zero hX0
    have hsub :
        (∑ n ∈ Finset.Icc 1 X, poleClearedTypeIIShort U n) =
          (∑ n ∈ Finset.Icc 1 X, (1 : ArithmeticFunction ℝ) n) -
            (∑ n ∈ Finset.Icc 1 X,
              (poleClearedMoebius U * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_comm (poleClearedMoebius U) (ArithmeticFunction.zeta : ArithmeticFunction ℝ)]
      rfl
    have h1_sum : (∑ n ∈ Finset.Icc 1 X, (1 : ArithmeticFunction ℝ) n) = 1 := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro n _ hn1; simp [hn1]
      · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨le_rfl, hX1⟩))
    rw [hsub, h1_sum, _root_.RHTower.sum_Icc_mul_apply]
    have hzeta_floor :
        ∀ d : ℕ,
          (∑ m ∈ Finset.Icc 1 (X / d), (ArithmeticFunction.zeta : ArithmeticFunction ℝ) m) =
            ((X / d : ℕ) : ℝ) := fun d => by
      have h1 :
          (∑ m ∈ Finset.Icc 1 (X / d), (ArithmeticFunction.zeta : ArithmeticFunction ℝ) m) =
            ∑ _m ∈ Finset.Icc 1 (X / d), (1 : ℝ) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
        simp [ArithmeticFunction.zeta_apply, hm0]
      rw [h1, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    have hre_range :
        (∑ d ∈ Finset.Icc 1 X,
            poleClearedMoebius U d *
              ∑ m ∈ Finset.Icc 1 (X / d), (ArithmeticFunction.zeta : ArithmeticFunction ℝ) m) =
          ∑ d ∈ Finset.Icc 1 (4 * U), poleClearedMoebius U d * ((X / d : ℕ) : ℝ) := by
      simp_rw [hzeta_floor]
      by_cases hX4U : X ≤ 4 * U
      · refine Finset.sum_subset
          (fun d hd => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1, le_trans (Finset.mem_Icc.mp hd).2 hX4U⟩)
          fun d hd hnot => ?_
        obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
        have hgt : X < d := by
          by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨hd1, by omega⟩)
        rw [Nat.div_eq_of_lt hgt, Nat.cast_zero, mul_zero]
      · symm
        refine Finset.sum_subset
          (fun d hd => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1, le_trans (Finset.mem_Icc.mp hd).2 (by omega)⟩)
          fun d hd hnot => ?_
        obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
        have hgt : 4 * U < d := by
          by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨hd1, by omega⟩)
        rw [poleClearedMoebius_eq_zero_of_gt hgt, zero_mul]
    rw [hre_range]
    have hcancel_X :
        1 - (∑ d ∈ Finset.Icc 1 (4 * U), poleClearedMoebius U d * ((X / d : ℕ) : ℝ)) =
          1 + ∑ d ∈ Finset.Icc 1 (4 * U),
            poleClearedMoebius U d * (((X % d : ℕ) : ℝ) / (d : ℝ)) := by
      have hfloor_split :
          ∀ d ∈ Finset.Icc 1 (4 * U),
            poleClearedMoebius U d * ((X / d : ℕ) : ℝ) =
              (X : ℝ) * (poleClearedMoebius U d / (d : ℝ)) -
                poleClearedMoebius U d * (((X % d : ℕ) : ℝ) / (d : ℝ)) := by
        intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hd_neR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hdm : (X : ℝ) = (d : ℝ) * ((X / d : ℕ) : ℝ) + ((X % d : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_add_mod X d).symm
        rw [hdm]
        field_simp [hd_neR]
        ring
      rw [Finset.sum_congr rfl hfloor_split, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_poleClearedMoebius_div_eq_zero hU, mul_zero, zero_sub, sub_neg_eq_add]
    rw [hcancel_X]
    have hrem_le :
        |∑ d ∈ Finset.Icc 1 (4 * U),
            poleClearedMoebius U d * (((X % d : ℕ) : ℝ) / (d : ℝ))| ≤ 4 * (U : ℝ) := by
      calc |∑ d ∈ Finset.Icc 1 (4 * U),
              poleClearedMoebius U d * (((X % d : ℕ) : ℝ) / (d : ℝ))|
          ≤ ∑ d ∈ Finset.Icc 1 (4 * U),
              |poleClearedMoebius U d * (((X % d : ℕ) : ℝ) / (d : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ Finset.Icc 1 (4 * U), (1 : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
            have hmod_le : |((X % d : ℕ) : ℝ) / (d : ℝ)| ≤ 1 := by
              rw [abs_of_nonneg (by positivity), div_le_one hd_pos]
              exact_mod_cast (Nat.mod_lt X hd1).le
            rw [abs_mul]
            calc |poleClearedMoebius U d| * |((X % d : ℕ) : ℝ) / (d : ℝ)|
                ≤ 1 * 1 := mul_le_mul (abs_poleClearedMoebius_le_one U d) hmod_le (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        _ = 4 * (U : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
              nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat]
    calc |1 + ∑ d ∈ Finset.Icc 1 (4 * U),
            poleClearedMoebius U d * (((X % d : ℕ) : ℝ) / (d : ℝ))|
        ≤ |1| + |∑ d ∈ Finset.Icc 1 (4 * U),
            poleClearedMoebius U d * (((X % d : ℕ) : ℝ) / (d : ℝ))| := abs_add_le _ _
      _ ≤ 1 + 4 * (U : ℝ) := by rw [abs_one]; linarith
      _ = 4 * (U : ℝ) + 1 := by ring

/-- Pole-cleared symmetric Vaughan bilinear sequence `τ̃_U * τ̃_V`. -/
def poleClearedDualBilinear (U V : ℕ) : ArithmeticFunction ℝ :=
  poleClearedTypeIIShort U * poleClearedTypeIIShort V

/-- Parity-cleared pole-annihilated Vaughan bilinear sequence. -/
def poleClearedParityBilinear (U V : ℕ) (k : ℕ) : ℝ :=
  poleClearedDualBilinear U V k - if 2 ∣ k then poleClearedDualBilinear U V (k / 2) else 0

/-- **Exact prime annihilation of `poleClearedDualBilinear U V`:**
for all `U, V ≥ 1` and **every** prime `p`, `poleClearedDualBilinear U V p = 0`. -/
theorem poleClearedDualBilinear_apply_prime
    {U V p : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hp : Nat.Prime p) :
    poleClearedDualBilinear U V p = 0 := by
  unfold poleClearedDualBilinear
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  rcases hp.eq_one_or_self_of_dvd x.1 ⟨x.2, hprod.symm⟩ with hx1 | hx1
  · rw [hx1, poleClearedTypeIIShort_eq_zero_of_le le_rfl hU, zero_mul]
  · have hx2 : x.2 = 1 := by
      have hp_pos : 0 < p := hp.pos
      nlinarith
    rw [hx2, poleClearedTypeIIShort_eq_zero_of_le le_rfl hV, mul_zero]

/-- Exact vanishing of `poleClearedParityBilinear U V` below `(U + 1)(V + 1)`. -/
theorem poleClearedParityBilinear_eq_zero_of_lt
    {U V k : ℕ} (hk : k < (U + 1) * (V + 1)) :
    poleClearedParityBilinear U V k = 0 := by
  have hraw : ∀ m : ℕ, m < (U + 1) * (V + 1) → poleClearedDualBilinear U V m = 0 := by
    intro m hm
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [poleClearedDualBilinear]
    · unfold poleClearedDualBilinear
      rw [ArithmeticFunction.mul_apply]
      refine Finset.sum_eq_zero fun x hx => ?_
      obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hx1 : 1 ≤ x.1 := by
        by_contra h0; have hz : x.1 = 0 := by omega
        rw [hz, zero_mul] at hprod; exact hm0 hprod.symm
      have hx2 : 1 ≤ x.2 := by
        by_contra h0; have hz : x.2 = 0 := by omega
        rw [hz, mul_zero] at hprod; exact hm0 hprod.symm
      by_cases hU' : x.1 ≤ U
      · rw [poleClearedTypeIIShort_eq_zero_of_le hx1 hU', zero_mul]
      · have hV' : x.2 ≤ V := by
          by_contra hgt
          have : (U + 1) * (V + 1) ≤ x.1 * x.2 := Nat.mul_le_mul (by omega) (by omega)
          omega
        rw [poleClearedTypeIIShort_eq_zero_of_le hx2 hV', mul_zero]
  unfold poleClearedParityBilinear
  rw [hraw k hk]
  split_ifs with h2
  · have hk2_lt : k / 2 < (U + 1) * (V + 1) := lt_of_le_of_lt (Nat.div_le_self k 2) hk
    rw [hraw (k / 2) hk2_lt]
    ring
  · ring

private lemma sum_divisors_card_le {m : ℕ} (hm1 : 1 ≤ m) :
    (∑ a ∈ Finset.Icc 1 m, (a.divisors.card : ℝ)) ≤ (m : ℝ) * (2 + Real.log (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hzz_eq :
      (∑ a ∈ Finset.Icc 1 m, (a.divisors.card : ℝ)) =
        ∑ a ∈ Finset.Icc 1 m,
          ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ArithmeticFunction.coe_zeta_mul_apply]
    have h1 : (∑ x ∈ a.divisors, (ArithmeticFunction.zeta : ArithmeticFunction ℝ) x) =
        ∑ _x ∈ a.divisors, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx0 : x ≠ 0 := (Nat.pos_of_mem_divisors hx).ne'
      simp [ArithmeticFunction.zeta_apply, hx0]
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hzz_eq, _root_.RHTower.sum_Icc_mul_apply]
  have hfloor :
      (∑ d ∈ Finset.Icc 1 m,
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) d *
            ∑ b ∈ Finset.Icc 1 (m / d), (ArithmeticFunction.zeta : ArithmeticFunction ℝ) b) ≤
        (m : ℝ) * ∑ d ∈ Finset.Icc 1 m, ((d : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have h1 : (ArithmeticFunction.zeta : ArithmeticFunction ℝ) d = 1 := by
      simp [ArithmeticFunction.zeta_apply, show d ≠ 0 by omega]
    have h2 : (∑ b ∈ Finset.Icc 1 (m / d), (ArithmeticFunction.zeta : ArithmeticFunction ℝ) b) =
        ((m / d : ℕ) : ℝ) := by
      have hc :
          (∑ b ∈ Finset.Icc 1 (m / d), (ArithmeticFunction.zeta : ArithmeticFunction ℝ) b) =
            ∑ _b ∈ Finset.Icc 1 (m / d), (1 : ℝ) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        have hb0 : b ≠ 0 := by have := (Finset.mem_Icc.mp hb).1; omega
        simp [ArithmeticFunction.zeta_apply, hb0]
      rw [hc, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    rw [h1, one_mul, h2, ← div_eq_mul_inv, le_div_iff₀ hd_pos]
    exact_mod_cast Nat.div_mul_le_self m d
  have hharm : (∑ d ∈ Finset.Icc 1 m, ((d : ℝ))⁻¹) ≤ 2 + Real.log (m : ℝ) := by
    have hmas := _root_.RHTower.abs_sum_inv_sub_log_sub_mascheroni_le m hm1
    have hγ_le1 : Real.eulerMascheroniConstant ≤ 1 :=
      Real.eulerMascheroniConstant_lt_two_thirds.le.trans (by norm_num)
    have h1m_le1 : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm1) hm_pos.le
    have hhi := (le_abs_self _).trans hmas
    linarith
  exact hfloor.trans (mul_le_mul_of_nonneg_left hharm hm_pos.le)

/-- **Square-root symmetric hyperbola cancellation for `poleClearedParityBilinear U V`:**
for all `U, V ≥ 1` and `K : ℕ`,
`|∑_{1 ≤ k ≤ K} poleClearedParityBilinear U V k| ≤ 4(4U + 4V + 2) √K (2 + log(K + 1)) + 2(4U + 1)(4V + 1)`. -/
theorem abs_sum_poleClearedParityBilinear_le
    {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (K : ℕ) :
    |∑ k ∈ Finset.Icc 1 K, poleClearedParityBilinear U V k| ≤
      4 * (4 * (U : ℝ) + 4 * (V : ℝ) + 2) * Real.sqrt (K : ℝ) * (2 + Real.log ((K : ℝ) + 1)) +
        2 * (4 * (U : ℝ) + 1) * (4 * (V : ℝ) + 1) := by
  have hraw_bound :
      ∀ N : ℕ,
        |∑ n ∈ Finset.Icc 1 N, poleClearedDualBilinear U V n| ≤
          2 * (4 * (U : ℝ) + 4 * (V : ℝ) + 2) * Real.sqrt (N : ℝ) * (2 + Real.log ((N : ℝ) + 1)) +
            (4 * (U : ℝ) + 1) * (4 * (V : ℝ) + 1) := by
    intro N
    rcases eq_or_ne N 0 with rfl | hN0
    · simp; positivity
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
      unfold poleClearedDualBilinear
      rw [sum_Icc_mul_hyperbola (poleClearedTypeIIShort U) (poleClearedTypeIIShort V) N]
      set m : ℕ := Nat.sqrt N
      have hm1 : 1 ≤ m := Nat.le_sqrt.mpr (by omega : 1 * 1 ≤ N)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_mul_self hm_pos.le]
        exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le N)
      have hlogm_le : Real.log (m : ℝ) ≤ Real.log ((N : ℝ) + 1) := by
        refine Real.log_le_log hm_pos ?_
        have hmN : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le_self N
        linarith
      have hdiv_m :
          (∑ a ∈ Finset.Icc 1 m, (a.divisors.card : ℝ)) ≤
            Real.sqrt (N : ℝ) * (2 + Real.log ((N : ℝ) + 1)) := by
        calc (∑ a ∈ Finset.Icc 1 m, (a.divisors.card : ℝ))
            ≤ (m : ℝ) * (2 + Real.log (m : ℝ)) := sum_divisors_card_le hm1
          _ ≤ Real.sqrt (N : ℝ) * (2 + Real.log ((N : ℝ) + 1)) := by
              have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
              exact mul_le_mul hm_le_sqrt (by linarith) (by linarith) (Real.sqrt_nonneg _)
      have hstrip1 :
          |∑ a ∈ Finset.Icc 1 m,
              poleClearedTypeIIShort U a * ∑ b ∈ Finset.Icc 1 (N / a), poleClearedTypeIIShort V b| ≤
            2 * (4 * (V : ℝ) + 1) * Real.sqrt (N : ℝ) * (2 + Real.log ((N : ℝ) + 1)) := by
        calc |∑ a ∈ Finset.Icc 1 m,
                poleClearedTypeIIShort U a * ∑ b ∈ Finset.Icc 1 (N / a), poleClearedTypeIIShort V b|
            ≤ ∑ a ∈ Finset.Icc 1 m,
                |poleClearedTypeIIShort U a * ∑ b ∈ Finset.Icc 1 (N / a), poleClearedTypeIIShort V b| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a ∈ Finset.Icc 1 m, (2 * (a.divisors.card : ℝ)) * (4 * (V : ℝ) + 1) := by
              refine Finset.sum_le_sum fun a ha => ?_
              rw [abs_mul]
              exact mul_le_mul
                (abs_poleClearedTypeIIShort_le_two_mul_divisors (Finset.mem_Icc.mp ha).1)
                (abs_sum_poleClearedTypeIIShort_le hV (N / a))
                (abs_nonneg _) (by positivity)
          _ = 2 * (4 * (V : ℝ) + 1) * ∑ a ∈ Finset.Icc 1 m, (a.divisors.card : ℝ) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
          _ ≤ 2 * (4 * (V : ℝ) + 1) * (Real.sqrt (N : ℝ) * (2 + Real.log ((N : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hdiv_m (by positivity)
          _ = 2 * (4 * (V : ℝ) + 1) * Real.sqrt (N : ℝ) * (2 + Real.log ((N : ℝ) + 1)) := by ring
      have hstrip2 :
          |∑ b ∈ Finset.Icc 1 m,
              poleClearedTypeIIShort V b * ∑ a ∈ Finset.Icc 1 (N / b), poleClearedTypeIIShort U a| ≤
            2 * (4 * (U : ℝ) + 1) * Real.sqrt (N : ℝ) * (2 + Real.log ((N : ℝ) + 1)) := by
        calc |∑ b ∈ Finset.Icc 1 m,
                poleClearedTypeIIShort V b * ∑ a ∈ Finset.Icc 1 (N / b), poleClearedTypeIIShort U a|
            ≤ ∑ b ∈ Finset.Icc 1 m,
                |poleClearedTypeIIShort V b * ∑ a ∈ Finset.Icc 1 (N / b), poleClearedTypeIIShort U a| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ b ∈ Finset.Icc 1 m, (2 * (b.divisors.card : ℝ)) * (4 * (U : ℝ) + 1) := by
              refine Finset.sum_le_sum fun b hb => ?_
              rw [abs_mul]
              exact mul_le_mul
                (abs_poleClearedTypeIIShort_le_two_mul_divisors (Finset.mem_Icc.mp hb).1)
                (abs_sum_poleClearedTypeIIShort_le hU (N / b))
                (abs_nonneg _) (by positivity)
          _ = 2 * (4 * (U : ℝ) + 1) * ∑ b ∈ Finset.Icc 1 m, (b.divisors.card : ℝ) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
          _ ≤ 2 * (4 * (U : ℝ) + 1) * (Real.sqrt (N : ℝ) * (2 + Real.log ((N : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hdiv_m (by positivity)
          _ = 2 * (4 * (U : ℝ) + 1) * Real.sqrt (N : ℝ) * (2 + Real.log ((N : ℝ) + 1)) := by ring
      have hsq :
          |(∑ a ∈ Finset.Icc 1 m, poleClearedTypeIIShort U a) *
              (∑ b ∈ Finset.Icc 1 m, poleClearedTypeIIShort V b)| ≤
            (4 * (U : ℝ) + 1) * (4 * (V : ℝ) + 1) := by
        rw [abs_mul]
        exact mul_le_mul (abs_sum_poleClearedTypeIIShort_le hU m)
          (abs_sum_poleClearedTypeIIShort_le hV m) (abs_nonneg _) (by positivity)
      have htri : ∀ x y z : ℝ, |x + y - z| ≤ |x| + |y| + |z| := fun x y z => by
        linarith [abs_sub (x + y) z, abs_add_le x y]
      linarith [htri
        (∑ a ∈ Finset.Icc 1 m,
          poleClearedTypeIIShort U a * ∑ b ∈ Finset.Icc 1 (N / a), poleClearedTypeIIShort V b)
        (∑ b ∈ Finset.Icc 1 m,
          poleClearedTypeIIShort V b * ∑ a ∈ Finset.Icc 1 (N / b), poleClearedTypeIIShort U a)
        ((∑ a ∈ Finset.Icc 1 m, poleClearedTypeIIShort U a) *
          (∑ b ∈ Finset.Icc 1 m, poleClearedTypeIIShort V b)),
        hstrip1, hstrip2, hsq]
  have hparity_sum :
      (∑ k ∈ Finset.Icc 1 K, poleClearedParityBilinear U V k) =
        (∑ k ∈ Finset.Icc 1 K, poleClearedDualBilinear U V k) -
          (∑ m ∈ Finset.Icc 1 (K / 2), poleClearedDualBilinear U V m) := by
    unfold poleClearedParityBilinear
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun k => k / 2) (fun m => 2 * m) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨_, hkK⟩, h2k⟩ := hk
      have hk2_1 : 1 ≤ k / 2 := by
        rcases h2k with ⟨m, rfl⟩
        have hm1 : 1 ≤ m := by omega
        rwa [Nat.mul_div_right m zero_lt_two]
      exact Finset.mem_Icc.mpr ⟨hk2_1, Nat.div_le_div_right hkK⟩
    · intro m hm
      obtain ⟨hm1, hmK2⟩ := Finset.mem_Icc.mp hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, le_trans (Nat.mul_le_mul_left 2 hmK2) (Nat.mul_div_le K 2)⟩, ⟨m, rfl⟩⟩
    · intro k hk
      rw [Finset.mem_filter] at hk
      exact Nat.mul_div_cancel' hk.2
    · intro m _; exact Nat.mul_div_right m zero_lt_two
    · intro _ _; rfl
  rw [hparity_sum]
  have hK2_le : (K / 2 : ℕ) ≤ K := Nat.div_le_self K 2
  have hK2_leR : ((K / 2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2_le
  have hsqrt_mono : Real.sqrt ((K / 2 : ℕ) : ℝ) ≤ Real.sqrt (K : ℝ) :=
    Real.sqrt_le_sqrt hK2_leR
  have hlog_mono : Real.log (((K / 2 : ℕ) : ℝ) + 1) ≤ Real.log ((K : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlogK2_nn : 0 ≤ Real.log (((K / 2 : ℕ) : ℝ) + 1) :=
    Real.log_nonneg (by
      have h0 : (0 : ℝ) ≤ ((K / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith)
  have hrawK := hraw_bound K
  have hrawK2_step :
      2 * (4 * (U : ℝ) + 4 * (V : ℝ) + 2) * Real.sqrt ((K / 2 : ℕ) : ℝ) *
          (2 + Real.log (((K / 2 : ℕ) : ℝ) + 1)) ≤
        2 * (4 * (U : ℝ) + 4 * (V : ℝ) + 2) * Real.sqrt (K : ℝ) * (2 + Real.log ((K : ℝ) + 1)) :=
    mul_le_mul
      (mul_le_mul_of_nonneg_left hsqrt_mono (by positivity))
      (by linarith)
      (by linarith)
      (by positivity)
  have hrawK2 := hraw_bound (K / 2)
  have htri_sub := abs_sub
    (∑ k ∈ Finset.Icc 1 K, poleClearedDualBilinear U V k)
    (∑ m ∈ Finset.Icc 1 (K / 2), poleClearedDualBilinear U V m)
  linarith

/-- Half-margin `(Re w - 1/2) / 2` right of the critical line. -/
def poleClearedHalfMargin (w : ℂ) : ℝ :=
  (w.re - 1 / 2) / 2

/-- Explicit power-majorant constant `C_{U,V}(eps)` satisfying
`|∑_{1 ≤ k ≤ n} poleClearedParityBilinear U V k| ≤ C_{U,V}(eps) · n^{1/2 + eps}` for `eps > 0, n ≥ 1`. -/
def poleClearedPowerConst (U V : ℕ) (eps : ℝ) : ℝ :=
  4 * (4 * (U : ℝ) + 4 * (V : ℝ) + 2) * (3 + 1 / eps) +
    2 * (4 * (U : ℝ) + 1) * (4 * (V : ℝ) + 1)

theorem abs_sum_poleClearedParityBilinear_le_power
    {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) {eps : ℝ} (heps : 0 < eps) {n : ℕ} (hn : 1 ≤ n) :
    |∑ k ∈ Finset.Icc 1 n, poleClearedParityBilinear U V k| ≤
      poleClearedPowerConst U V eps * (n : ℝ) ^ (1 / 2 + eps) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogn_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ eps / eps := by
    rw [le_div_iff₀ heps, mul_comm]
    calc eps * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ eps) := (Real.log_rpow hn_pos eps).symm
      _ ≤ (n : ℝ) ^ eps - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos eps)
      _ ≤ (n : ℝ) ^ eps := by linarith
  have hlog_n1 : 2 + Real.log ((n : ℝ) + 1) ≤ (3 + 1 / eps) * (n : ℝ) ^ eps := by
    have h1 : Real.log ((n : ℝ) + 1) ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul two_ne_zero hn_pos.ne'] at h1
    have hnd_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ eps := Real.one_le_rpow hn_ge1 heps.le
    calc 2 + Real.log ((n : ℝ) + 1)
        ≤ 3 + (n : ℝ) ^ eps / eps := by linarith
      _ ≤ 3 * (n : ℝ) ^ eps + (1 / eps) * (n : ℝ) ^ eps := by
          have : (n : ℝ) ^ eps / eps = (1 / eps) * (n : ℝ) ^ eps := by ring
          nlinarith
      _ = (3 + 1 / eps) * (n : ℝ) ^ eps := by ring
  have hsqrt_mul : Real.sqrt (n : ℝ) * (n : ℝ) ^ eps = (n : ℝ) ^ (1 / 2 + eps) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]
  have hnd_half_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 + eps) :=
    Real.one_le_rpow hn_ge1 (by linarith)
  refine (abs_sum_poleClearedParityBilinear_le hU hV n).trans ?_
  unfold poleClearedPowerConst
  calc 4 * (4 * (U : ℝ) + 4 * (V : ℝ) + 2) * Real.sqrt (n : ℝ) * (2 + Real.log ((n : ℝ) + 1)) +
          2 * (4 * (U : ℝ) + 1) * (4 * (V : ℝ) + 1)
      ≤ 4 * (4 * (U : ℝ) + 4 * (V : ℝ) + 2) * Real.sqrt (n : ℝ) * ((3 + 1 / eps) * (n : ℝ) ^ eps) +
          2 * (4 * (U : ℝ) + 1) * (4 * (V : ℝ) + 1) * (n : ℝ) ^ (1 / 2 + eps) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left hlog_n1 (by positivity)
        · exact le_mul_of_one_le_right (by positivity) hnd_half_ge1
    _ = (4 * (4 * (U : ℝ) + 4 * (V : ℝ) + 2) * (3 + 1 / eps) +
          2 * (4 * (U : ℝ) + 1) * (4 * (V : ℝ) + 1)) * (n : ℝ) ^ (1 / 2 + eps) := by
        rw [← hsqrt_mul]; ring

/-- Finite Dirichlet polynomial `M̃_U(w) = ∑_{1 ≤ d ≤ 4U} poleClearedMoebius U d · d^{-w}`. -/
def poleClearedMoebiusDirichletPoly (U : ℕ) (w : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 (4 * U), (poleClearedMoebius U d : ℂ) * (d : ℂ) ^ (-w)

/-- Pole-free analytic generating function
`Ã_{U,V}(w) = (1 - 2^{-w})(1 - ζ(w) M̃_U(w))(1 - ζ(w) M̃_V(w))`. -/
def poleClearedAnalyticGen (U V : ℕ) (w : ℂ) : ℂ :=
  (1 - (2 : ℂ) ^ (-w)) *
    (1 - riemannZeta w * poleClearedMoebiusDirichletPoly U w) *
    (1 - riemannZeta w * poleClearedMoebiusDirichletPoly V w)

/-- Finite pole-cleared balanced bilinear Dirichlet polynomial `∑_{1 ≤ k ≤ K} c̃_{U,V}(k) k^{-w}`. -/
def poleClearedBilinearDirichletPoly (U V K : ℕ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 K, (poleClearedParityBilinear U V k : ℂ) * (k : ℂ) ^ (-w)

/-- Explicit `ζ`-free truncation tail bound on `Re w > 1/2`. -/
def poleClearedBilinearTailBound (U V K : ℕ) (w : ℂ) : ℝ :=
  poleClearedPowerConst U V (poleClearedHalfMargin w) *
    (1 + ‖w‖ / poleClearedHalfMargin w) *
    (K : ℝ) ^ (-poleClearedHalfMargin w)

private def poleClearedShift (U V : ℕ) (n : ℕ) : ℂ :=
  (poleClearedParityBilinear U V (n + 1) : ℂ)

private lemma dirichletPartialSum_poleClearedShift_eq (U V K : ℕ) (w : ℂ) :
    GaloisForLFunctions.RHTower.dirichletPartialSum (poleClearedShift U V) K w =
      poleClearedBilinearDirichletPoly U V K w := by
  unfold GaloisForLFunctions.RHTower.dirichletPartialSum poleClearedBilinearDirichletPoly
    poleClearedShift
  refine Finset.sum_nbij' (fun n => n + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
  · intro n hn; have := Finset.mem_range.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k hk; obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_range.mpr (by omega)
  · intro _ _; omega
  · intro k hk; have := (Finset.mem_Icc.mp hk).1; omega
  · intro n _; congr 2; push_cast; ring

open scoped LSeries.notation in
private lemma LSeries_poleClearedTypeIIShort_eq
    (W : ℕ) {w : ℂ} (hw : 1 < w.re) :
    LSeriesSummable (fun n : ℕ => (poleClearedTypeIIShort W n : ℂ)) w ∧
      LSeries (fun n : ℕ => (poleClearedTypeIIShort W n : ℂ)) w =
        1 - riemannZeta w * poleClearedMoebiusDirichletPoly W w := by
  set f_one : ℕ → ℂ := LSeries.delta
  set f_z : ℕ → ℂ := fun n => (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) n : ℝ) : ℂ)
  set f_mu : ℕ → ℂ := fun n => (poleClearedMoebius W n : ℂ)
  have hsum_one : LSeriesSummable f_one w :=
    summable_of_ne_finset_zero (s := {1}) fun n hn => by
      rw [LSeries.term_delta, if_neg (Finset.notMem_singleton.mp hn)]
  have hf_z_eq : ∀ {n : ℕ}, n ≠ 0 → f_z n = (1 : ℕ → ℂ) n := fun {n} hn => by
    dsimp only [f_z]; simp [ArithmeticFunction.zeta_apply, hn]
  have hsum_z : LSeriesSummable f_z w :=
    (LSeriesSummable_congr w hf_z_eq).mpr (LSeriesSummable_one_iff.mpr hw)
  have hl_z : LSeries f_z w = riemannZeta w := by
    rw [LSeries_congr hf_z_eq w, LSeries_one_eq_riemannZeta hw]
  have hsum_mu : LSeriesSummable f_mu w := by
    refine summable_of_ne_finset_zero (s := Finset.Icc 1 (4 * W)) fun n hn => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hgt : 4 * W < n := by
        by_contra hle; exact hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, by omega⟩)
      rw [LSeries.term_of_ne_zero hn0]; dsimp only [f_mu]
      rw [poleClearedMoebius_eq_zero_of_gt hgt, Complex.ofReal_zero, zero_div]
  have hl_mu : LSeries f_mu w = poleClearedMoebiusDirichletPoly W w := by
    unfold LSeries poleClearedMoebiusDirichletPoly
    rw [tsum_eq_sum (s := Finset.Icc 1 (4 * W))]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
      rw [LSeries.term_of_ne_zero hd0, div_eq_mul_inv, Complex.cpow_neg]
    · intro n hn
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hgt : 4 * W < n := by
          by_contra hle; exact hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, by omega⟩)
        rw [LSeries.term_of_ne_zero hn0]; dsimp only [f_mu]
        rw [poleClearedMoebius_eq_zero_of_gt hgt, Complex.ofReal_zero, zero_div]
  have hfun_eq : (fun n : ℕ => (poleClearedTypeIIShort W n : ℂ)) = f_one - (f_z ⍟ f_mu) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [poleClearedTypeIIShort, f_one, LSeries.delta]
    · dsimp only [Pi.sub_apply]
      change (((1 : ArithmeticFunction ℝ) n -
        ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * poleClearedMoebius W) n : ℝ) : ℂ) =
        f_one n - (f_z ⍟ f_mu) n
      rw [Complex.ofReal_sub, LSeries.convolution_def,
        ArithmeticFunction.mul_apply, Complex.ofReal_sum]
      congr 1
      · dsimp only [f_one, LSeries.delta]; rw [ArithmeticFunction.one_apply]; split_ifs <;> simp
      · exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_mul _ _
  rw [hfun_eq]
  have hconv := hsum_z.convolution hsum_mu
  refine ⟨hsum_one.sub hconv, ?_⟩
  rw [LSeries_sub hsum_one hconv, LSeries_convolution' hsum_z hsum_mu,
    show LSeries f_one w = 1 by simpa [f_one] using congrFun LSeries_delta w, hl_z, hl_mu]

open scoped LSeries.notation in
private lemma LSeries_poleClearedParityBilinear_eq
    (U V : ℕ) {w : ℂ} (hw : 1 < w.re) :
    LSeriesSummable (fun k : ℕ => (poleClearedParityBilinear U V k : ℂ)) w ∧
      LSeries (fun k : ℕ => (poleClearedParityBilinear U V k : ℂ)) w =
        poleClearedAnalyticGen U V w := by
  obtain ⟨hsU, hlU⟩ := LSeries_poleClearedTypeIIShort_eq U hw
  obtain ⟨hsV, hlV⟩ := LSeries_poleClearedTypeIIShort_eq V hw
  have hbil_eq :
      (fun k : ℕ => (poleClearedDualBilinear U V k : ℂ)) =
        (fun a : ℕ => (poleClearedTypeIIShort U a : ℂ)) ⍟
          (fun b : ℕ => (poleClearedTypeIIShort V b : ℂ)) := by
    ext k
    unfold poleClearedDualBilinear
    rw [ArithmeticFunction.mul_apply, LSeries.convolution_def, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_mul _ _
  have hsB : LSeriesSummable (fun k : ℕ => (poleClearedDualBilinear U V k : ℂ)) w := by
    rw [hbil_eq]; exact hsU.convolution hsV
  have hlB :
      LSeries (fun k : ℕ => (poleClearedDualBilinear U V k : ℂ)) w =
        (1 - riemannZeta w * poleClearedMoebiusDirichletPoly U w) *
          (1 - riemannZeta w * poleClearedMoebiusDirichletPoly V w) := by
    rw [hbil_eq, LSeries_convolution' hsU hsV, hlU, hlV]
  set f_par : ℕ → ℂ := fun n => if n = 1 then 1 else if n = 2 then -1 else 0
  have hsum_par : LSeriesSummable f_par w := by
    refine summable_of_ne_finset_zero (s := {1, 2}) fun n hn => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.term_of_ne_zero hn0]; dsimp only [f_par]
      rw [if_neg hn.1, if_neg hn.2, zero_div]
  have hl_par : LSeries f_par w = 1 - (2 : ℂ) ^ (-w) := by
    unfold LSeries
    rw [tsum_eq_sum (s := ({1, 2} : Finset ℕ))]
    · rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ 2),
        LSeries.term_of_ne_zero one_ne_zero, LSeries.term_of_ne_zero two_ne_zero]
      dsimp only [f_par]
      simp [div_eq_mul_inv, Complex.cpow_neg, sub_eq_add_neg]
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rw [LSeries.term_of_ne_zero hn0]; dsimp only [f_par]
        rw [if_neg hn.1, if_neg hn.2, zero_div]
  have hconv_par :
      ∀ {k : ℕ}, k ≠ 0 →
        (poleClearedParityBilinear U V k : ℂ) =
          (f_par ⍟ (fun m : ℕ => (poleClearedDualBilinear U V m : ℂ))) k := by
    intro k hk0
    unfold poleClearedParityBilinear
    rw [LSeries.convolution_def]
    dsimp only
    rw [Complex.ofReal_sub]
    by_cases h2k : 2 ∣ k
    · rw [if_pos h2k]
      have hpair_ne : ((1 : ℕ), k) ≠ (2, k / 2) := fun h => by
        have h1 := congrArg Prod.fst h; dsimp only at h1; omega
      have hsub : ({(1, k), (2, k / 2)} : Finset (ℕ × ℕ)) ⊆ k.divisorsAntidiagonal := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul k, hk0⟩
        · exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' h2k, hk0⟩
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hpair_ne]
        dsimp only [f_par]; simp [sub_eq_add_neg]
      · intro x hx hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
        have hx1_ne1 : x.1 ≠ 1 := fun h1 => hnot.1 (Prod.ext h1 (by rw [h1, one_mul] at hprod; exact hprod))
        have hx1_ne2 : x.1 ≠ 2 := fun h2 => hnot.2 (Prod.ext h2 (by
          rw [← hprod, h2, Nat.mul_div_right _ zero_lt_two]))
        dsimp only [f_par]; rw [if_neg hx1_ne1, if_neg hx1_ne2, zero_mul]
    · rw [if_neg h2k, Complex.ofReal_zero, sub_zero]
      have h1_mem : (1, k) ∈ k.divisorsAntidiagonal :=
        Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul k, hk0⟩
      rw [Finset.sum_eq_single (1, k)]
      · dsimp only [f_par]; simp
      · intro x hx hne
        obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
        have hx1_ne1 : x.1 ≠ 1 := fun h1 => hne (Prod.ext h1 (by rw [h1, one_mul] at hprod; exact hprod))
        have hx1_ne2 : x.1 ≠ 2 := fun h2 => h2k ⟨x.2, by rw [← hprod, h2]⟩
        dsimp only [f_par]; rw [if_neg hx1_ne1, if_neg hx1_ne2, zero_mul]
      · intro hnot; exact False.elim (hnot h1_mem)
  refine ⟨(LSeriesSummable_congr w hconv_par).mpr (hsum_par.convolution hsB), ?_⟩
  rw [LSeries_congr hconv_par w, LSeries_convolution' hsum_par hsB, hl_par, hlB]
  unfold poleClearedAnalyticGen
  ring

private lemma differentiable_poleClearedMoebiusDirichletPoly (U : ℕ) :
    Differentiable ℂ (poleClearedMoebiusDirichletPoly U) := by
  unfold poleClearedMoebiusDirichletPoly
  refine Differentiable.fun_sum fun d hd => ?_
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  have hrewrite : (fun w : ℂ => (poleClearedMoebius U d : ℂ) * (d : ℂ) ^ (-w)) =
      fun w : ℂ => (poleClearedMoebius U d : ℂ) * Complex.exp (Complex.log (d : ℂ) * (-w)) := by
    ext w; rw [Complex.cpow_def_of_ne_zero hd_ne]
  rw [hrewrite]
  exact (Complex.differentiable_exp.comp
    (differentiable_id.neg.const_mul (Complex.log (d : ℂ)))).const_mul _

private lemma rpow_neg_step_le {eps : ℝ} (heps : 0 < eps) {n : ℕ} (hn : 2 ≤ n) :
    eps * (n : ℝ) ^ (-eps - 1) ≤ ((n - 1 : ℕ) : ℝ) ^ (-eps) - (n : ℝ) ^ (-eps) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hn1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  set y : ℝ := ((n - 1 : ℕ) : ℝ) / (n : ℝ)
  have hy_pos : 0 < y := div_pos hn1_pos hn_pos
  have h1_sub_y : 1 - y = 1 / (n : ℝ) := by
    dsimp only [y]; rw [hn1_eq]; field_simp [hn_pos.ne']; ring
  have hlog_y : 1 / (n : ℝ) ≤ -Real.log y := by
    have hle := Real.log_le_sub_one_of_pos hy_pos
    linarith [h1_sub_y]
  have hexp_le : 1 + eps / (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ (-eps) / (n : ℝ) ^ (-eps) := by
    have hmul_eps : eps / (n : ℝ) ≤ -eps * Real.log y := by
      calc eps / (n : ℝ) = eps * (1 / (n : ℝ)) := by ring
        _ ≤ eps * (-Real.log y) := mul_le_mul_of_nonneg_left hlog_y heps.le
        _ = -eps * Real.log y := by ring
    calc 1 + eps / (n : ℝ)
        ≤ -eps * Real.log y + 1 := by linarith
      _ ≤ Real.exp (-eps * Real.log y) := Real.add_one_le_exp _
      _ = y ^ (-eps) := by
          rw [Real.rpow_def_of_pos hy_pos]; congr 1; ring
      _ = ((n - 1 : ℕ) : ℝ) ^ (-eps) / (n : ℝ) ^ (-eps) :=
          Real.div_rpow hn1_pos.le hn_pos.le (-eps)
  have hnd_pos : 0 < (n : ℝ) ^ (-eps) := Real.rpow_pos_of_pos hn_pos (-eps)
  have hmul_nd := (le_div_iff₀ hnd_pos).mp hexp_le
  have hpow_comb : (n : ℝ) ^ (-eps) * (eps / (n : ℝ)) = eps * (n : ℝ) ^ (-eps - 1) := by
    have h1 : (n : ℝ) ^ (-eps - 1) = (n : ℝ) ^ (-eps) * (n : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_add hn_pos (-eps) (-1)
    rw [h1, Real.rpow_neg_one]
    ring
  linarith

/-- **Unconditional convergence and explicit `ζ`-free truncation bound across ALL of `Re w > 1/2`:**
for all `U, V ≥ 1`, `K ≥ 1`, and every `w ∈ ℂ` with `1 / 2 < Re w` and `w ≠ 1`,
`‖poleClearedAnalyticGen U V w - poleClearedBilinearDirichletPoly U V K w‖ ≤ poleClearedBilinearTailBound U V K w`. -/
theorem norm_poleClearedAnalyticGen_sub_dirichletPoly_le
    {U V K : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hK : 1 ≤ K)
    {w : ℂ} (hw : 1 / 2 < w.re) (hw1 : w ≠ 1) :
    ‖poleClearedAnalyticGen U V w - poleClearedBilinearDirichletPoly U V K w‖ ≤
      poleClearedBilinearTailBound U V K w := by
  set eps : ℝ := poleClearedHalfMargin w
  have heps_pos : 0 < eps := by unfold eps poleClearedHalfMargin; linarith
  set σ₀ : ℝ := 1 / 2 + eps / 2
  have hσ₀_lt_w : ((σ₀ : ℝ) : ℂ).re < w.re := by
    rw [Complex.ofReal_re]; dsimp only [σ₀, eps, poleClearedHalfMargin]; linarith
  have hconv_σ₀ : GaloisForLFunctions.RHTower.DirichletConvergesAt (poleClearedShift U V) (σ₀ : ℂ) := by
    set eps₀ : ℝ := eps / 4
    have heps₀_pos : 0 < eps₀ := by dsimp only [eps₀]; linarith
    have hα_nn : (0 : ℝ) ≤ 1 / 2 + eps₀ := by positivity
    have hα_lt : 1 / 2 + eps₀ < ((σ₀ : ℝ) : ℂ).re := by
      rw [Complex.ofReal_re]; dsimp only [σ₀, eps₀]; linarith
    have hC0 : 0 ≤ poleClearedPowerConst U V eps₀ := by
      unfold poleClearedPowerConst; positivity
    refine GaloisForLFunctions.RHTower.tendsto_dirichlet_partialSum_of_poly_bounded
      hC0 hα_nn (fun N => ?_) hα_lt
    rcases eq_or_ne N 0 with rfl | hN0
    · simp; positivity
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
      have hsum_eq :
          (∑ n ∈ Finset.range N, poleClearedShift U V n) =
            ((∑ k ∈ Finset.Icc 1 N, poleClearedParityBilinear U V k : ℝ) : ℂ) := by
        unfold poleClearedShift
        rw [Complex.ofReal_sum]
        refine Finset.sum_nbij' (fun n => n + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
        · intro n hn; have := Finset.mem_range.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro k hk; obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
          exact Finset.mem_range.mpr (by omega)
        · intro _ _; omega
        · intro k hk; have := (Finset.mem_Icc.mp hk).1; omega
        · intro _ _; rfl
      rw [hsum_eq, Complex.norm_real, Real.norm_eq_abs]
      refine (abs_sum_poleClearedParityBilinear_le_power hU hV heps₀_pos hN1).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg N) (by linarith) hα_nn) hC0
  have hconv_w : GaloisForLFunctions.RHTower.DirichletConvergesAt (poleClearedShift U V) w :=
    GaloisForLFunctions.RHTower.tendsto_dirichlet_partialSum_of_re_lt hconv_σ₀ hσ₀_lt_w
  have hsum_eq_gen :
      GaloisForLFunctions.RHTower.dirichletSum (poleClearedShift U V) w =
        poleClearedAnalyticGen U V w := by
    set Ω : Set ℂ := {z : ℂ | ((σ₀ : ℝ) : ℂ).re < z.re}
    have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
    have hΩ_conn : IsPreconnected Ω := by
      refine (?_ : Convex ℝ Ω).isPreconnected
      intro x hx y hy a b ha hb hab
      simp only [Ω, Set.mem_setOf_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_add] at hab; subst hab; linarith
      · have h1 : a * σ₀ < a * x.re := mul_lt_mul_of_pos_left hx ha_pos
        have h2 : b * σ₀ ≤ b * y.re := mul_le_mul_of_nonneg_left hy.le hb
        calc σ₀ = (a + b) * σ₀ := by rw [hab, one_mul]
          _ = a * σ₀ + b * σ₀ := by ring
          _ < a * x.re + b * y.re := by linarith
    have hF_diff : DifferentiableOn ℂ
        (fun z : ℂ => (z - 1) ^ 2 * GaloisForLFunctions.RHTower.dirichletSum (poleClearedShift U V) z) Ω :=
      (((differentiable_id.sub_const (1 : ℂ)).pow 2).differentiableOn).mul
        (GaloisForLFunctions.RHTower.differentiableOn_dirichletSum hconv_σ₀)
    have h2_diff : Differentiable ℂ (fun z : ℂ => 1 - (2 : ℂ) ^ (-z)) := by
      have hrw : (fun z : ℂ => 1 - (2 : ℂ) ^ (-z)) =
          fun z : ℂ => 1 - Complex.exp (Complex.log (2 : ℂ) * (-z)) := by
        ext z; rw [Complex.cpow_def_of_ne_zero two_ne_zero]
      rw [hrw]
      exact (differentiable_const (1 : ℂ)).sub
        (Complex.differentiable_exp.comp (differentiable_id.neg.const_mul _))
    set G_ent : ℂ → ℂ := fun z =>
      (1 - (2 : ℂ) ^ (-z)) *
        ((z - 1) - _root_.RHTower.zetaEntire z * poleClearedMoebiusDirichletPoly U z) *
        ((z - 1) - _root_.RHTower.zetaEntire z * poleClearedMoebiusDirichletPoly V z)
    have hG_diff : Differentiable ℂ G_ent := by
      dsimp only [G_ent]
      exact (h2_diff.mul
        ((differentiable_id.sub_const 1).sub
          (_root_.RHTower.differentiable_zetaEntire.mul
            (differentiable_poleClearedMoebiusDirichletPoly U)))).mul
        ((differentiable_id.sub_const 1).sub
          (_root_.RHTower.differentiable_zetaEntire.mul
            (differentiable_poleClearedMoebiusDirichletPoly V)))
    have hF_an : AnalyticOnNhd ℂ
        (fun z : ℂ => (z - 1) ^ 2 * GaloisForLFunctions.RHTower.dirichletSum (poleClearedShift U V) z) Ω :=
      hF_diff.analyticOnNhd hΩ_open
    have hG_an : AnalyticOnNhd ℂ G_ent Ω := hG_diff.differentiableOn.analyticOnNhd hΩ_open
    set x₁ : ℝ := max 2 (σ₀ + 1)
    have hx₁_Ω : (x₁ : ℂ) ∈ Ω := by
      show ((σ₀ : ℝ) : ℂ).re < (x₁ : ℂ).re
      simp only [Complex.ofReal_re, x₁]
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hagree :
        (fun z : ℂ => (z - 1) ^ 2 * GaloisForLFunctions.RHTower.dirichletSum (poleClearedShift U V) z)
          =ᶠ[𝓝 (x₁ : ℂ)] G_ent := by
      have hV_open : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hx₁_V : (x₁ : ℂ) ∈ {z : ℂ | 1 < z.re} := by
        show 1 < (x₁ : ℂ).re
        simp only [Complex.ofReal_re, x₁]
        exact lt_of_lt_of_le one_lt_two (le_max_left _ _)
      filter_upwards [Filter.inter_mem (hV_open.mem_nhds hx₁_V) (hΩ_open.mem_nhds hx₁_Ω)] with z hz
      have hz1 : 1 < z.re := hz.1
      have hzΩ : ((σ₀ : ℝ) : ℂ).re < z.re := hz.2
      have hzne : z ≠ 1 := by intro h; rw [h] at hz1; simp at hz1
      obtain ⟨hL_sum, hL_val⟩ := LSeries_poleClearedParityBilinear_eq U V hz1
      have hdir_eq_L :
          GaloisForLFunctions.RHTower.dirichletSum (poleClearedShift U V) z =
            LSeries (fun k : ℕ => (poleClearedParityBilinear U V k : ℂ)) z := by
        have ht1 := GaloisForLFunctions.RHTower.tendsto_dirichletSum
          (GaloisForLFunctions.RHTower.tendsto_dirichlet_partialSum_of_re_lt hconv_σ₀ hzΩ)
        have ht2 :
            Tendsto
              (fun N : ℕ => GaloisForLFunctions.RHTower.dirichletPartialSum (poleClearedShift U V) N z)
              atTop (𝓝 (LSeries (fun k : ℕ => (poleClearedParityBilinear U V k : ℂ)) z)) := by
          unfold LSeries
          have htsum := (hL_sum.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
          refine htsum.congr fun N => ?_
          dsimp only [Function.comp]
          rw [dirichletPartialSum_poleClearedShift_eq]
          unfold poleClearedBilinearDirichletPoly
          rw [Finset.sum_range_succ']
          simp only [LSeries.term_zero, add_zero]
          refine Finset.sum_nbij' (fun n => n + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
          · intro n hn; have := Finset.mem_range.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro k hk; obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
            exact Finset.mem_range.mpr (by omega)
          · intro _ _; omega
          · intro k hk; have := (Finset.mem_Icc.mp hk).1; omega
          · intro n _
            rw [LSeries.term_of_ne_zero (by omega : n + 1 ≠ 0), div_eq_mul_inv, Complex.cpow_neg]
        exact tendsto_nhds_unique ht1 ht2
      rw [hdir_eq_L, hL_val]
      dsimp only [G_ent]
      rw [_root_.RHTower.zetaEntire_eq hzne]
      unfold poleClearedAnalyticGen
      ring
    have heq := hF_an.eqOn_of_preconnected_of_eventuallyEq hG_an hΩ_conn hx₁_Ω hagree
    have hw_val := heq (show w ∈ Ω from hσ₀_lt_w)
    dsimp only [G_ent] at hw_val
    rw [_root_.RHTower.zetaEntire_eq hw1] at hw_val
    have hsub_ne : (w - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hw1)
    refine mul_left_cancel₀ hsub_ne ?_
    calc (w - 1) ^ 2 * GaloisForLFunctions.RHTower.dirichletSum (poleClearedShift U V) w
        = (1 - (2 : ℂ) ^ (-w)) *
            (w - 1 - (w - 1) * riemannZeta w * poleClearedMoebiusDirichletPoly U w) *
            (w - 1 - (w - 1) * riemannZeta w * poleClearedMoebiusDirichletPoly V w) := hw_val
      _ = (w - 1) ^ 2 * poleClearedAnalyticGen U V w := by
          unfold poleClearedAnalyticGen; ring
  set C_p : ℝ := poleClearedPowerConst U V eps
  have hCp_nn : 0 ≤ C_p := by unfold C_p poleClearedPowerConst; positivity
  set A : ℕ → ℂ := fun n => ((∑ k ∈ Finset.Icc 1 n, poleClearedParityBilinear U V k : ℝ) : ℂ)
  have hA_bound : ∀ n : ℕ, 1 ≤ n → ‖A n‖ ≤ C_p * (n : ℝ) ^ (1 / 2 + eps) := by
    intro n hn
    dsimp only [A, C_p]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_sum_poleClearedParityBilinear_le_power hU hV heps_pos hn
  have hblock :
      ∀ N : ℕ, K + 1 ≤ N →
        ‖poleClearedBilinearDirichletPoly U V N w - poleClearedBilinearDirichletPoly U V K w‖ ≤
          C_p * (N : ℝ) ^ (-eps) + poleClearedBilinearTailBound U V K w := by
    intro N hKN
    have habel_id :
        poleClearedBilinearDirichletPoly U V N w - poleClearedBilinearDirichletPoly U V K w =
          A N * (N : ℂ) ^ (-w) - A K * ((K + 1 : ℕ) : ℂ) ^ (-w) +
            ∑ n ∈ Finset.Ico (K + 1) N,
              A n * ((n : ℂ) ^ (-w) - ((n + 1 : ℕ) : ℂ) ^ (-w)) := by
      unfold poleClearedBilinearDirichletPoly
      clear hA_bound
      induction N, hKN using Nat.le_induction with
      | base =>
        have hsplit : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hAK1 : A (K + 1) - A K = (poleClearedParityBilinear U V (K + 1) : ℂ) := by
          dsimp only [A]
          rw [hsplit, Finset.sum_insert (by simp), Complex.ofReal_add]
          ring
        rw [hsplit, Finset.sum_insert (by simp), Finset.Ico_self, Finset.sum_empty, add_zero]
        linear_combination -((K + 1 : ℕ) : ℂ) ^ (-w) * hAK1
      | succ m _ ih =>
        have hsplit_p : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hAm1 : A (m + 1) - A m = (poleClearedParityBilinear U V (m + 1) : ℂ) := by
          dsimp only [A]
          rw [hsplit_p, Finset.sum_insert (by simp), Complex.ofReal_add]
          ring
        have hsplit_ico : Finset.Ico (K + 1) (m + 1) = insert m (Finset.Ico (K + 1) m) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsplit_p, Finset.sum_insert (by simp), hsplit_ico, Finset.sum_insert (by simp)]
        linear_combination ih - ((m + 1 : ℕ) : ℂ) ^ (-w) * hAm1
    have hN1 : 1 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hw_re_pos : 0 < w.re := by linarith
    have hw_re_eq : 1 / 2 + eps - w.re = -eps := by
      dsimp only [eps, poleClearedHalfMargin]; ring
    rw [habel_id]
    have hterm_N : ‖A N * (N : ℂ) ^ (-w)‖ ≤ C_p * (N : ℝ) ^ (-eps) := by
      rw [norm_mul, show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, Complex.neg_re]
      calc ‖A N‖ * (N : ℝ) ^ (-w.re)
          ≤ (C_p * (N : ℝ) ^ (1 / 2 + eps)) * (N : ℝ) ^ (-w.re) :=
            mul_le_mul_of_nonneg_right (hA_bound N hN1) (by positivity)
        _ = C_p * ((N : ℝ) ^ (1 / 2 + eps) * (N : ℝ) ^ (-w.re)) := by ring
        _ = C_p * (N : ℝ) ^ (-eps) := by
            rw [← Real.rpow_add hN_pos, show 1 / 2 + eps + -w.re = -eps by linarith]
    have hterm_K : ‖A K * ((K + 1 : ℕ) : ℂ) ^ (-w)‖ ≤ C_p * (K : ℝ) ^ (-eps) := by
      have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
      rw [norm_mul, show ((K + 1 : ℕ) : ℂ) = (((K + 1 : ℕ) : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos hK1_pos, Complex.neg_re]
      have hK1_le : (((K + 1 : ℕ) : ℝ)) ^ (-w.re) ≤ (K : ℝ) ^ (-w.re) :=
        Real.rpow_le_rpow_of_nonpos hK_pos (by exact_mod_cast Nat.le_succ K) (by linarith)
      calc ‖A K‖ * (((K + 1 : ℕ) : ℝ)) ^ (-w.re)
          ≤ (C_p * (K : ℝ) ^ (1 / 2 + eps)) * (K : ℝ) ^ (-w.re) :=
            mul_le_mul (hA_bound K hK) hK1_le (by positivity) (by positivity)
        _ = C_p * ((K : ℝ) ^ (1 / 2 + eps) * (K : ℝ) ^ (-w.re)) := by ring
        _ = C_p * (K : ℝ) ^ (-eps) := by
            rw [← Real.rpow_add hK_pos, show 1 / 2 + eps + -w.re = -eps by linarith]
    have hsum_mid :
        ‖∑ n ∈ Finset.Ico (K + 1) N, A n * ((n : ℂ) ^ (-w) - ((n + 1 : ℕ) : ℂ) ^ (-w))‖ ≤
          C_p * (‖w‖ / eps) * (K : ℝ) ^ (-eps) := by
      have htele_rpow :
          (∑ n ∈ Finset.Ico (K + 1) N, (((n - 1 : ℕ) : ℝ) ^ (-eps) - (n : ℝ) ^ (-eps))) ≤
            (K : ℝ) ^ (-eps) := by
        have hexact :
            ∀ r : ℕ, K + 1 ≤ r →
              (∑ n ∈ Finset.Ico (K + 1) r, (((n - 1 : ℕ) : ℝ) ^ (-eps) - (n : ℝ) ^ (-eps))) =
                (K : ℝ) ^ (-eps) - ((r - 1 : ℕ) : ℝ) ^ (-eps) := by
          intro r hr
          induction r, hr using Nat.le_induction with
          | base => simp
          | succ j _ ihj =>
            have hs : Finset.Ico (K + 1) (j + 1) = insert j (Finset.Ico (K + 1) j) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hs, Finset.sum_insert (by simp), ihj, Nat.add_sub_cancel]
            ring
        rw [hexact N hKN]
        have hnn : 0 ≤ (((N - 1 : ℕ) : ℝ)) ^ (-eps) := by positivity
        linarith
      calc ‖∑ n ∈ Finset.Ico (K + 1) N, A n * ((n : ℂ) ^ (-w) - ((n + 1 : ℕ) : ℂ) ^ (-w))‖
          ≤ ∑ n ∈ Finset.Ico (K + 1) N, ‖A n * ((n : ℂ) ^ (-w) - ((n + 1 : ℕ) : ℂ) ^ (-w))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Ico (K + 1) N,
              C_p * (‖w‖ / eps) * (((n - 1 : ℕ) : ℝ) ^ (-eps) - (n : ℝ) ^ (-eps)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            obtain ⟨hn_lo, _⟩ := Finset.mem_Ico.mp hn
            have hn2 : 2 ≤ n := by omega
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            rw [norm_mul]
            have hdiff_le : ‖(n : ℂ) ^ (-w) - ((n + 1 : ℕ) : ℂ) ^ (-w)‖ ≤ ‖w‖ * (n : ℝ) ^ (-w.re - 1) := by
              have hstep := GaloisForLFunctions.RHTower.norm_cpow_unit_diff_le hw_re_pos hn_pos
              have hc1 : ((n : ℝ) : ℂ) = (n : ℂ) := by norm_cast
              have hc2 : (((n : ℝ) + 1 : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by norm_cast
              rwa [hc1, hc2] at hstep
            have hstep_eps :
                (n : ℝ) ^ (-eps - 1) ≤ (1 / eps) * (((n - 1 : ℕ) : ℝ) ^ (-eps) - (n : ℝ) ^ (-eps)) := by
              rw [one_div_mul_eq_div, le_div_iff₀ heps_pos, mul_comm]
              exact rpow_neg_step_le heps_pos hn2
            calc ‖A n‖ * ‖(n : ℂ) ^ (-w) - ((n + 1 : ℕ) : ℂ) ^ (-w)‖
                ≤ (C_p * (n : ℝ) ^ (1 / 2 + eps)) * (‖w‖ * (n : ℝ) ^ (-w.re - 1)) :=
                  mul_le_mul (hA_bound n (by omega)) hdiff_le (norm_nonneg _) (by positivity)
              _ = C_p * ‖w‖ * ((n : ℝ) ^ (1 / 2 + eps) * (n : ℝ) ^ (-w.re - 1)) := by ring
              _ = C_p * ‖w‖ * (n : ℝ) ^ (-eps - 1) := by
                  rw [← Real.rpow_add hn_pos, show 1 / 2 + eps + (-w.re - 1) = -eps - 1 by linarith]
              _ ≤ C_p * ‖w‖ * ((1 / eps) * (((n - 1 : ℕ) : ℝ) ^ (-eps) - (n : ℝ) ^ (-eps))) :=
                  mul_le_mul_of_nonneg_left hstep_eps (by positivity)
              _ = C_p * (‖w‖ / eps) * (((n - 1 : ℕ) : ℝ) ^ (-eps) - (n : ℝ) ^ (-eps)) := by ring
        _ = C_p * (‖w‖ / eps) *
              ∑ n ∈ Finset.Ico (K + 1) N, (((n - 1 : ℕ) : ℝ) ^ (-eps) - (n : ℝ) ^ (-eps)) := by
            rw [← Finset.mul_sum]
        _ ≤ C_p * (‖w‖ / eps) * (K : ℝ) ^ (-eps) :=
            mul_le_mul_of_nonneg_left htele_rpow (by positivity)
    have htri :
        ‖A N * (N : ℂ) ^ (-w) - A K * ((K + 1 : ℕ) : ℂ) ^ (-w) +
            ∑ n ∈ Finset.Ico (K + 1) N, A n * ((n : ℂ) ^ (-w) - ((n + 1 : ℕ) : ℂ) ^ (-w))‖ ≤
          ‖A N * (N : ℂ) ^ (-w)‖ + ‖A K * ((K + 1 : ℕ) : ℂ) ^ (-w)‖ +
            ‖∑ n ∈ Finset.Ico (K + 1) N, A n * ((n : ℂ) ^ (-w) - ((n + 1 : ℕ) : ℂ) ^ (-w))‖ := by
      refine (norm_add_le _ _).trans ?_
      linarith [norm_sub_le (A N * (N : ℂ) ^ (-w)) (A K * ((K + 1 : ℕ) : ℂ) ^ (-w))]
    unfold poleClearedBilinearTailBound
    dsimp only [C_p, eps] at hterm_N hterm_K hsum_mid ⊢
    calc ‖A N * (N : ℂ) ^ (-w) - A K * ((K + 1 : ℕ) : ℂ) ^ (-w) +
            ∑ n ∈ Finset.Ico (K + 1) N, A n * ((n : ℂ) ^ (-w) - ((n + 1 : ℕ) : ℂ) ^ (-w))‖
        ≤ poleClearedPowerConst U V (poleClearedHalfMargin w) * (N : ℝ) ^ (-poleClearedHalfMargin w) +
            poleClearedPowerConst U V (poleClearedHalfMargin w) * (K : ℝ) ^ (-poleClearedHalfMargin w) +
            poleClearedPowerConst U V (poleClearedHalfMargin w) * (‖w‖ / poleClearedHalfMargin w) *
              (K : ℝ) ^ (-poleClearedHalfMargin w) := by
          linarith [htri, hterm_N, hterm_K, hsum_mid]
      _ = poleClearedPowerConst U V (poleClearedHalfMargin w) * (N : ℝ) ^ (-poleClearedHalfMargin w) +
            poleClearedPowerConst U V (poleClearedHalfMargin w) *
              (1 + ‖w‖ / poleClearedHalfMargin w) * (K : ℝ) ^ (-poleClearedHalfMargin w) := by ring
  have hpoly_tend :
      Tendsto (fun N : ℕ => poleClearedBilinearDirichletPoly U V N w)
        atTop (𝓝 (poleClearedAnalyticGen U V w)) := by
    rw [← hsum_eq_gen]
    exact (GaloisForLFunctions.RHTower.tendsto_dirichletSum hconv_w).congr fun N =>
      dirichletPartialSum_poleClearedShift_eq U V N w
  have hlhs_tend :
      Tendsto
        (fun N : ℕ => ‖poleClearedBilinearDirichletPoly U V N w - poleClearedBilinearDirichletPoly U V K w‖)
        atTop (𝓝 ‖poleClearedAnalyticGen U V w - poleClearedBilinearDirichletPoly U V K w‖) :=
    (hpoly_tend.sub tendsto_const_nhds).norm
  have hrhs_tend :
      Tendsto
        (fun N : ℕ => C_p * (N : ℝ) ^ (-eps) + poleClearedBilinearTailBound U V K w)
        atTop (𝓝 (poleClearedBilinearTailBound U V K w)) := by
    have h0 : Tendsto (fun N : ℕ => C_p * (N : ℝ) ^ (-eps)) atTop (𝓝 0) := by
      simpa using (GaloisForLFunctions.RHTower.tendsto_rpow_neg_nat_atTop heps_pos).const_mul C_p
    simpa using h0.add tendsto_const_nhds
  refine le_of_tendsto_of_tendsto hlhs_tend hrhs_tend ?_
  filter_upwards [eventually_ge_atTop (K + 1)] with N hKN
  exact hblock N hKN

/-- **Unconditional convergence of `poleClearedBilinearDirichletPoly U V K w` across `Re w > 1/2` (`w ≠ 1`).** -/
theorem tendsto_poleClearedBilinearDirichletPoly
    {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) {w : ℂ} (hw : 1 / 2 < w.re) (hw1 : w ≠ 1) :
    Tendsto (fun K : ℕ => poleClearedBilinearDirichletPoly U V K w)
      atTop (𝓝 (poleClearedAnalyticGen U V w)) := by
  have heps : 0 < poleClearedHalfMargin w := by unfold poleClearedHalfMargin; linarith
  have htail : Tendsto (fun K : ℕ => poleClearedBilinearTailBound U V K w) atTop (𝓝 0) := by
    unfold poleClearedBilinearTailBound
    simpa using (GaloisForLFunctions.RHTower.tendsto_rpow_neg_nat_atTop heps).const_mul
      (poleClearedPowerConst U V (poleClearedHalfMargin w) * (1 + ‖w‖ / poleClearedHalfMargin w))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ htail
  filter_upwards [eventually_ge_atTop 1] with K hK
  rw [norm_sub_rev]
  exact norm_poleClearedAnalyticGen_sub_dirichletPoly_le hU hV hK hw hw1

/-- Strict `1 / 4` lower bound on the parity prefactor `‖1 - 2^{-w}‖` for all `Re w > 1 / 2`. -/
theorem quarter_lt_norm_one_sub_two_neg_cpow {w : ℂ} (hw : 1 / 2 < w.re) :
    (1 / 4 : ℝ) < ‖1 - (2 : ℂ) ^ (-w)‖ := by
  have hnorm_2w : ‖(2 : ℂ) ^ (-w)‖ = (2 : ℝ) ^ (-w.re) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, Complex.neg_re]
  have h2_lt : (2 : ℝ) ^ (-w.re) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  have hhalf_lt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 3 / 4 := by
    have hpos1 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 < (3 / 4 : ℝ) ^ 2 := by
      rw [← Real.rpow_mul_natCast zero_le_two, show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num,
        Real.rpow_neg_one]
      norm_num
    nlinarith
  have htri : 1 - ‖(2 : ℂ) ^ (-w)‖ ≤ ‖(1 : ℂ) - (2 : ℂ) ^ (-w)‖ := by
    simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) ((2 : ℂ) ^ (-w))
  linarith

/-- **Pointwise zero exclusion from pole-cleared finite bilinear domination (`Re w > 1/2`):**
if `‖poleClearedBilinearDirichletPoly U V K w‖ + poleClearedBilinearTailBound U V K w < ‖1 - 2^{-w}‖`
at some finite `(U, V, K)` (`U, V, K ≥ 1`), then `riemannZeta w ≠ 0`. -/
theorem riemannZeta_ne_zero_of_poleClearedBilinear_lt
    {U V K : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hK : 1 ≤ K)
    {w : ℂ} (hw : 1 / 2 < w.re) (hw1 : w ≠ 1)
    (hdom : ‖poleClearedBilinearDirichletPoly U V K w‖ + poleClearedBilinearTailBound U V K w <
      ‖1 - (2 : ℂ) ^ (-w)‖) :
    riemannZeta w ≠ 0 := by
  intro hζ0
  have hgen : poleClearedAnalyticGen U V w = 1 - (2 : ℂ) ^ (-w) := by
    unfold poleClearedAnalyticGen
    simp [hζ0]
  have htail := norm_poleClearedAnalyticGen_sub_dirichletPoly_le hU hV hK hw hw1
  rw [hgen] at htail
  have htri :
      ‖1 - (2 : ℂ) ^ (-w)‖ ≤
        ‖(1 - (2 : ℂ) ^ (-w)) - poleClearedBilinearDirichletPoly U V K w‖ +
          ‖poleClearedBilinearDirichletPoly U V K w‖ := by
    calc ‖1 - (2 : ℂ) ^ (-w)‖
        = ‖((1 - (2 : ℂ) ^ (-w)) - poleClearedBilinearDirichletPoly U V K w) +
            poleClearedBilinearDirichletPoly U V K w‖ := by ring_nf
      _ ≤ ‖(1 - (2 : ℂ) ^ (-w)) - poleClearedBilinearDirichletPoly U V K w‖ +
            ‖poleClearedBilinearDirichletPoly U V K w‖ := norm_add_le _ _
  linarith

/-! ### Part 4: Linear All-Strip Barban–Vehov Convergence (`Re w > 0`) and Quadratic Cutoff -/

/-- Linear pole-cleared short Dirichlet polynomial `∑_{U < n ≤ K} τ̃_U(n) n^{-w}` (supported above `U`). -/
def poleClearedShortDirichletPoly (U K : ℕ) (w : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc (U + 1) K, (poleClearedTypeIIShort U n : ℂ) * (n : ℂ) ^ (-w)

/-- Explicit `ζ`-free Abel truncation bound across the entire open right half-plane `0 < Re w`. -/
def poleClearedShortTailBound (U K : ℕ) (w : ℂ) : ℝ :=
  2 * (4 * (U : ℝ) + 1) * (1 + ‖w‖ / w.re) * ((K : ℝ) + 1) ^ (-w.re)

private def poleClearedShortShift (U : ℕ) (n : ℕ) : ℂ :=
  (poleClearedTypeIIShort U (n + 1) : ℂ)

private lemma dirichletPartialSum_poleClearedShortShift_eq (U K : ℕ) (w : ℂ) :
    GaloisForLFunctions.RHTower.dirichletPartialSum (poleClearedShortShift U) K w =
      poleClearedShortDirichletPoly U K w := by
  unfold GaloisForLFunctions.RHTower.dirichletPartialSum poleClearedShortDirichletPoly
    poleClearedShortShift
  have hfull :
      (∑ n ∈ Finset.range K, (poleClearedTypeIIShort U (n + 1) : ℂ) * (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-w)) =
        ∑ k ∈ Finset.Icc 1 K, (poleClearedTypeIIShort U k : ℂ) * (k : ℂ) ^ (-w) := by
    refine Finset.sum_nbij' (fun n => n + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
    · intro n hn; have := Finset.mem_range.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k hk; obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro _ _; omega
    · intro k hk; have := (Finset.mem_Icc.mp hk).1; omega
    · intro n _; congr 2; push_cast; ring
  rw [hfull]
  symm
  refine Finset.sum_subset
    (fun k hk => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega, (Finset.mem_Icc.mp hk).2⟩)
    fun k hk hnot => ?_
  obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
  have hkU : k ≤ U := by
    by_contra hgt; exact hnot (Finset.mem_Icc.mpr ⟨by omega, hkK⟩)
  rw [poleClearedTypeIIShort_eq_zero_of_le hk1 hkU, Complex.ofReal_zero, zero_mul]

/-- **All-strip unconditional convergence and explicit `ζ`-free tail for `poleClearedShortDirichletPoly`
across ALL of `0 < Re w` (`w ≠ 1`):**
because `|∑_{1 ≤ n ≤ X} poleClearedTypeIIShort U n| ≤ 4 U + 1` is uniformly bounded (`α = 0`),
`∑_{U < n ≤ K} τ̃_U(n) n^{-w}` approximates `1 - ζ(w) M̃_U(w)` across the entire open right half-plane
`0 < Re w` (`w ≠ 1`, including on the critical line `Re w = 1 / 2`) with explicit `ζ`-free error
`poleClearedShortTailBound U K w`. -/
theorem norm_one_sub_zeta_mul_poleClearedMoebius_sub_le
    {U : ℕ} (hU : 1 ≤ U) (K : ℕ) {w : ℂ} (hw : 0 < w.re) (hw1 : w ≠ 1) :
    ‖(1 - riemannZeta w * poleClearedMoebiusDirichletPoly U w) -
        poleClearedShortDirichletPoly U K w‖ ≤
      poleClearedShortTailBound U K w := by
  have hC0 : (0 : ℝ) ≤ 4 * (U : ℝ) + 1 := by positivity
  have hpartial0 :
      ∀ N : ℕ,
        ‖GaloisForLFunctions.RHTower.dirichletPartialSum (poleClearedShortShift U) N 0‖ ≤
          4 * (U : ℝ) + 1 := by
    intro N
    have heq :
        GaloisForLFunctions.RHTower.dirichletPartialSum (poleClearedShortShift U) N 0 =
          ((∑ k ∈ Finset.Icc 1 N, poleClearedTypeIIShort U k : ℝ) : ℂ) := by
      unfold GaloisForLFunctions.RHTower.dirichletPartialSum poleClearedShortShift
      rw [Complex.ofReal_sum]
      refine Finset.sum_nbij' (fun n => n + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
      · intro n hn; have := Finset.mem_range.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k hk; obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
        exact Finset.mem_range.mpr (by omega)
      · intro _ _; omega
      · intro k hk; have := (Finset.mem_Icc.mp hk).1; omega
      · intro n _; simp
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    exact abs_sum_poleClearedTypeIIShort_le hU N
  have hsum_range_le :
      ∀ N : ℕ, ‖∑ n ∈ Finset.range N, poleClearedShortShift U n‖ ≤
        (4 * (U : ℝ) + 1) * ((N : ℝ) + 1) ^ (0 : ℝ) := by
    intro N
    rw [Real.rpow_zero, mul_one]
    have h0eq :
        (∑ n ∈ Finset.range N, poleClearedShortShift U n) =
          GaloisForLFunctions.RHTower.dirichletPartialSum (poleClearedShortShift U) N 0 := by
      unfold GaloisForLFunctions.RHTower.dirichletPartialSum
      refine Finset.sum_congr rfl fun n _ => by simp
    rw [h0eq]
    exact hpartial0 N
  set σ₀ : ℝ := w.re / 2
  have hσ₀_pos : 0 < ((σ₀ : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; dsimp only [σ₀]; linarith
  have hσ₀_lt_w : ((σ₀ : ℝ) : ℂ).re < w.re := by rw [Complex.ofReal_re]; dsimp only [σ₀]; linarith
  have hconv_σ₀ : GaloisForLFunctions.RHTower.DirichletConvergesAt (poleClearedShortShift U) (σ₀ : ℂ) :=
    GaloisForLFunctions.RHTower.tendsto_dirichlet_partialSum_of_poly_bounded
      hC0 le_rfl hsum_range_le hσ₀_pos
  have hconv_w : GaloisForLFunctions.RHTower.DirichletConvergesAt (poleClearedShortShift U) w :=
    GaloisForLFunctions.RHTower.tendsto_dirichlet_partialSum_of_re_lt hconv_σ₀ hσ₀_lt_w
  have hsum_eq :
      GaloisForLFunctions.RHTower.dirichletSum (poleClearedShortShift U) w =
        1 - riemannZeta w * poleClearedMoebiusDirichletPoly U w := by
    set Ω : Set ℂ := {z : ℂ | ((σ₀ : ℝ) : ℂ).re < z.re}
    have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
    have hΩ_conn : IsPreconnected Ω := by
      refine (?_ : Convex ℝ Ω).isPreconnected
      intro x hx y hy a b ha hb hab
      simp only [Ω, Set.mem_setOf_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_add] at hab; subst hab; linarith
      · have h1 : a * σ₀ < a * x.re := mul_lt_mul_of_pos_left hx ha_pos
        have h2 : b * σ₀ ≤ b * y.re := mul_le_mul_of_nonneg_left hy.le hb
        calc σ₀ = (a + b) * σ₀ := by rw [hab, one_mul]
          _ = a * σ₀ + b * σ₀ := by ring
          _ < a * x.re + b * y.re := by linarith
    have hF_an : AnalyticOnNhd ℂ
        (fun z : ℂ => (z - 1) * GaloisForLFunctions.RHTower.dirichletSum (poleClearedShortShift U) z) Ω :=
      (((differentiable_id.sub_const (1 : ℂ)).differentiableOn).mul
        (GaloisForLFunctions.RHTower.differentiableOn_dirichletSum hconv_σ₀)).analyticOnNhd hΩ_open
    set G_ent : ℂ → ℂ := fun z =>
      (z - 1) - _root_.RHTower.zetaEntire z * poleClearedMoebiusDirichletPoly U z
    have hG_an : AnalyticOnNhd ℂ G_ent Ω :=
      (((differentiable_id.sub_const 1).sub
        (_root_.RHTower.differentiable_zetaEntire.mul
          (differentiable_poleClearedMoebiusDirichletPoly U))).differentiableOn).analyticOnNhd hΩ_open
    set x₁ : ℝ := max 2 (σ₀ + 1)
    have hx₁_Ω : (x₁ : ℂ) ∈ Ω := by
      show ((σ₀ : ℝ) : ℂ).re < (x₁ : ℂ).re
      simp only [Complex.ofReal_re, x₁]
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hagree :
        (fun z : ℂ => (z - 1) * GaloisForLFunctions.RHTower.dirichletSum (poleClearedShortShift U) z)
          =ᶠ[𝓝 (x₁ : ℂ)] G_ent := by
      have hV_open : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hx₁_V : (x₁ : ℂ) ∈ {z : ℂ | 1 < z.re} := by
        show 1 < (x₁ : ℂ).re
        simp only [Complex.ofReal_re, x₁]
        exact lt_of_lt_of_le one_lt_two (le_max_left _ _)
      filter_upwards [Filter.inter_mem (hV_open.mem_nhds hx₁_V) (hΩ_open.mem_nhds hx₁_Ω)] with z hz
      have hz1 : 1 < z.re := hz.1
      have hzΩ : ((σ₀ : ℝ) : ℂ).re < z.re := hz.2
      have hzne : z ≠ 1 := by intro h; rw [h] at hz1; simp at hz1
      obtain ⟨hL_sum, hL_val⟩ := LSeries_poleClearedTypeIIShort_eq U hz1
      have hdir_eq_L :
          GaloisForLFunctions.RHTower.dirichletSum (poleClearedShortShift U) z =
            LSeries (fun n : ℕ => (poleClearedTypeIIShort U n : ℂ)) z := by
        have ht1 := GaloisForLFunctions.RHTower.tendsto_dirichletSum
          (GaloisForLFunctions.RHTower.tendsto_dirichlet_partialSum_of_re_lt hconv_σ₀ hzΩ)
        have ht2 :
            Tendsto
              (fun N : ℕ => GaloisForLFunctions.RHTower.dirichletPartialSum (poleClearedShortShift U) N z)
              atTop (𝓝 (LSeries (fun n : ℕ => (poleClearedTypeIIShort U n : ℂ)) z)) := by
          unfold LSeries
          have htsum := (hL_sum.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
          refine htsum.congr fun N => ?_
          dsimp only [Function.comp]
          unfold GaloisForLFunctions.RHTower.dirichletPartialSum poleClearedShortShift
          rw [Finset.sum_range_succ']
          simp only [LSeries.term_zero, add_zero]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [LSeries.term_of_ne_zero (by omega : n + 1 ≠ 0), div_eq_mul_inv, Complex.cpow_neg]
          congr 2
          push_cast
          ring
        exact tendsto_nhds_unique ht1 ht2
      rw [hdir_eq_L, hL_val]
      dsimp only [G_ent]
      rw [_root_.RHTower.zetaEntire_eq hzne]
      ring
    have heq := hF_an.eqOn_of_preconnected_of_eventuallyEq hG_an hΩ_conn hx₁_Ω hagree
    have hw_val := heq (show w ∈ Ω from hσ₀_lt_w)
    dsimp only [G_ent] at hw_val
    rw [_root_.RHTower.zetaEntire_eq hw1] at hw_val
    refine mul_left_cancel₀ (sub_ne_zero.mpr hw1) ?_
    calc (w - 1) * GaloisForLFunctions.RHTower.dirichletSum (poleClearedShortShift U) w
        = w - 1 - (w - 1) * riemannZeta w * poleClearedMoebiusDirichletPoly U w := hw_val
      _ = (w - 1) * (1 - riemannZeta w * poleClearedMoebiusDirichletPoly U w) := by ring
  have htail := GaloisForLFunctions.RHTower.norm_dirichletSum_sub_partialSum_le
    hpartial0 (s := w) (by simpa using hw) hconv_w K
  rw [hsum_eq, dirichletPartialSum_poleClearedShortShift_eq] at htail
  simpa only [sub_zero, Complex.sub_re, Complex.zero_re, poleClearedShortTailBound] using htail

/-- **Uniform `Re w - 1/2`-independent quadratic cutoff across ALL `1 / 2 ≤ Re w` (`w ≠ 1`):**
whenever `64 (4 U + 1)^2 (1 + 2 ‖w‖)^2 ≤ K + 1`, `poleClearedShortTailBound U K w ≤ 1 / 4` holds
uniformly right down to and including the critical line `Re w = 1 / 2`. Consequently,
`‖poleClearedShortDirichletPoly U K w‖ < 3 / 4` at that quadratic length forces `riemannZeta w ≠ 0`. -/
theorem poleClearedShortTailBound_le_quarter_of_quadratic_cutoff
    {U K : ℕ} (hU : 1 ≤ U) {w : ℂ} (hw : 1 / 2 ≤ w.re)
    (hK : 64 * (4 * (U : ℝ) + 1) ^ 2 * (1 + 2 * ‖w‖) ^ 2 ≤ (K : ℝ) + 1) :
    poleClearedShortTailBound U K w ≤ 1 / 4 := by
  unfold poleClearedShortTailBound
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hK1_ge1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    linarith
  have hw_pos : 0 < w.re := by linarith
  have hfrac_le : 1 + ‖w‖ / w.re ≤ 1 + 2 * ‖w‖ := by
    have hdiv : ‖w‖ / w.re ≤ 2 * ‖w‖ := by
      rw [div_le_iff₀ hw_pos]
      nlinarith [norm_nonneg w]
    linarith
  set M : ℝ := 8 * (4 * (U : ℝ) + 1) * (1 + 2 * ‖w‖)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hM_sq : M ^ 2 ≤ (K : ℝ) + 1 := by
    dsimp only [M]
    calc (8 * (4 * (U : ℝ) + 1) * (1 + 2 * ‖w‖)) ^ 2
        = 64 * (4 * (U : ℝ) + 1) ^ 2 * (1 + 2 * ‖w‖) ^ 2 := by ring
      _ ≤ (K : ℝ) + 1 := hK
  have hrpow_exp : ((K : ℝ) + 1) ^ (-w.re) ≤ ((K : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hK1_ge1 (by linarith)
  have hrpow_M : ((K : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ M⁻¹ := by
    rw [Real.rpow_neg hK1_pos.le]
    refine inv_anti₀ hM_pos ?_
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hM_pos.le]
    exact Real.sqrt_le_sqrt hM_sq
  calc 2 * (4 * (U : ℝ) + 1) * (1 + ‖w‖ / w.re) * ((K : ℝ) + 1) ^ (-w.re)
      ≤ 2 * (4 * (U : ℝ) + 1) * (1 + 2 * ‖w‖) * M⁻¹ := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hfrac_le (by positivity))
          (hrpow_exp.trans hrpow_M) (by positivity) (by positivity)
    _ = 1 / 4 := by
        dsimp only [M]
        field_simp [hM_pos.ne']
        ring

/-- **Margin-free quadratic-length zero exclusion on `1 / 2 ≤ Re w` (`w ≠ 1`):**
if `64 (4 U + 1)^2 (1 + 2 ‖w‖)^2 ≤ K + 1` and `‖poleClearedShortDirichletPoly U K w‖ < 3 / 4`,
then `riemannZeta w ≠ 0`. -/
theorem riemannZeta_ne_zero_of_poleClearedShort_quadratic_lt
    {U K : ℕ} (hU : 1 ≤ U) {w : ℂ} (hw : 1 / 2 ≤ w.re) (hw1 : w ≠ 1)
    (hK : 64 * (4 * (U : ℝ) + 1) ^ 2 * (1 + 2 * ‖w‖) ^ 2 ≤ (K : ℝ) + 1)
    (hpoly : ‖poleClearedShortDirichletPoly U K w‖ < 3 / 4) :
    riemannZeta w ≠ 0 := by
  intro hζ0
  have h1 := norm_one_sub_zeta_mul_poleClearedMoebius_sub_le hU K (by linarith) hw1
  rw [hζ0, zero_mul, sub_zero] at h1
  have h2 := poleClearedShortTailBound_le_quarter_of_quadratic_cutoff hU hw hK
  have htri :
      (1 : ℝ) ≤
        ‖(1 : ℂ) - poleClearedShortDirichletPoly U K w‖ + ‖poleClearedShortDirichletPoly U K w‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖((1 : ℂ) - poleClearedShortDirichletPoly U K w) + poleClearedShortDirichletPoly U K w‖ := by
          ring_nf
      _ ≤ ‖(1 : ℂ) - poleClearedShortDirichletPoly U K w‖ + ‖poleClearedShortDirichletPoly U K w‖ :=
          norm_add_le _ _
  linarith

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan
