import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadTail.ResonanceCount

/-!
# Cut averages and the moment majorant

For j ≠ k exactly a quarter of the cuts σ : I → Bool put j on the true side and k
on the false side (the count factorizes over the coordinates); for j = k none does.
So the cut parts of a gap sum average to a quarter of its off-diagonal part, and by
Cauchy–Schwarz |off|² ≤ 16 · 2^{-|I|} ∑_σ |cut_σ|². For a finite family of gap sums
and F = ∑_m |off_m|², Jensen and the multinomial expansion give the majorant

  F^q ≤ 16^q 2^{-|I|} ∑_σ ∑_{μ : [q] → M} |∏_i cut_{σ, μ_i}|²,

each of whose terms is a decoupled product. With maximally projective energies the
long-time mean of the majorant is at most 16^q (q!)² (∑_m ∑_p |c_{m,p}|²)^q.
-/

open Finset Filter Topology
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadTail
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Cut counting.** For j ≠ k, a quarter of all cuts put j on the true side and k
on the false side. -/
theorem four_mul_sum_cut {j k : I} (hjk : j ≠ k) :
    4*∑ σ : I → Bool, (if σ j = true ∧ σ k = false then (1:ℂ) else 0) = 2^Fintype.card I := by
  have hfac (σ : I → Bool) : (if σ j = true ∧ σ k = false then (1:ℂ) else 0) =
      ∏ i, ((if i = j then (if σ i = true then 1 else 0) else 1)*
        (if i = k then (if σ i = false then 1 else 0) else 1)) := by
    rw [prod_mul_distrib, Fintype.prod_ite_eq', Fintype.prod_ite_eq']
    by_cases h1 : σ j = true <;> by_cases h2 : σ k = false <;> simp [h1, h2]
  have hcol (i : I) : ∑ b : Bool, ((if i = j then (if b = true then (1:ℂ) else 0) else 1)*
        (if i = k then (if b = false then 1 else 0) else 1)) =
      2*((if i = j then 1/2 else 1)*(if i = k then 1/2 else 1)) := by
    rw [Fintype.sum_bool]
    by_cases h1 : i = j
    · subst h1
      simp only [if_true, hjk, if_false]
      norm_num
    · by_cases h2 : i = k
      · subst h2
        simp only [if_true, h1, if_false]
        norm_num
      · simp only [h1, h2, if_false]
        norm_num
  calc 4*∑ σ : I → Bool, (if σ j = true ∧ σ k = false then (1:ℂ) else 0)
      = 4*∏ i, ∑ b : Bool, ((if i = j then (if b = true then (1:ℂ) else 0) else 1)*
          (if i = k then (if b = false then 1 else 0) else 1)) := by
        rw [Fintype.prod_sum]
        exact congrArg _ (sum_congr rfl fun σ _ => hfac σ)
    _ = 2^Fintype.card I := by
        rw [prod_congr rfl fun i _ => hcol i, prod_mul_distrib, prod_mul_distrib, prod_const,
          Fintype.prod_ite_eq', Fintype.prod_ite_eq', card_univ]
        ring

/-- Cut part of a gap sum: the amplitudes of the pairs cut by σ. -/
def cutSum (E : I → ℝ) (σ : I → Bool) (c : I × I → ℂ) (t : ℝ) : ℂ :=
  ∑ p, (if σ p.1 = true ∧ σ p.2 = false then c p else 0)*gapExp E p t

/-- Off-diagonal part of a gap sum. -/
def offSum (E : I → ℝ) (c : I × I → ℂ) (t : ℝ) : ℂ :=
  ∑ p, (if p.1 = p.2 then 0 else c p)*gapExp E p t

omit [DecidableEq I] in
theorem continuous_cutSum (E : I → ℝ) (σ : I → Bool) (c : I × I → ℂ) :
    Continuous (cutSum E σ c) :=
  continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_gapExp E p)

/-- The cut parts average to a quarter of the off-diagonal part. -/
theorem four_mul_sum_cutSum (E : I → ℝ) (c : I × I → ℂ) (t : ℝ) :
    4*∑ σ : I → Bool, cutSum E σ c t = (2:ℂ)^Fintype.card I*offSum E c t := by
  simp only [cutSum, offSum]
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.1 = p.2
  · rw [if_pos hp, zero_mul, mul_zero]
    have h0 (σ : I → Bool) : (if σ p.1 = true ∧ σ p.2 = false then c p else 0)*gapExp E p t = 0 := by
      rw [if_neg fun h => by rw [hp] at h; simp_all, zero_mul]
    rw [sum_congr rfl fun σ _ => h0 σ, sum_const_zero, mul_zero]
  · rw [if_neg hp]
    have h1 : ∑ σ : I → Bool, (if σ p.1 = true ∧ σ p.2 = false then c p else 0)*gapExp E p t =
        (∑ σ : I → Bool, if σ p.1 = true ∧ σ p.2 = false then (1:ℂ) else 0)*(c p*gapExp E p t) := by
      rw [sum_mul]
      exact sum_congr rfl fun σ _ => by split_ifs <;> ring
    rw [h1, ← mul_assoc, four_mul_sum_cut hp]

/-- **Decoupling.** |off|² ≤ 16 · 2^{-|I|} ∑_σ |cut_σ|². -/
theorem normSq_offSum_le (E : I → ℝ) (c : I × I → ℂ) (t : ℝ) :
    ‖offSum E c t‖^2 ≤ 16/2^Fintype.card I*∑ σ : I → Bool, ‖cutSum E σ c t‖^2 := by
  have hN : (0:ℝ) < 2^Fintype.card I := by positivity
  have h1 : (2:ℝ)^Fintype.card I*‖offSum E c t‖ ≤ 4*∑ σ : I → Bool, ‖cutSum E σ c t‖ := by
    have h := congrArg norm (four_mul_sum_cutSum E c t)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_ofNat] at h
    rw [← h]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
  have h2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (I → Bool)))
    (f := fun σ => ‖cutSum E σ c t‖)
  rw [card_univ, Fintype.card_fun, Fintype.card_bool] at h2
  push_cast at h2
  have h3 := pow_le_pow_left₀ (by positivity) h1 2
  rw [div_mul_eq_mul_div, le_div_iff₀ hN]
  refine le_of_mul_le_mul_left ?_ hN
  nlinarith [h2, h3]

variable {M : Type*} [Fintype M]

/-- The moment majorant 16^q 2^{-|I|} ∑_σ ∑_μ |∏_i cut_{σ, μ_i}|². -/
def momentMajorant (E : I → ℝ) (c : M → I × I → ℂ) (q : ℕ) (t : ℝ) : ℝ :=
  ∑ σ : I → Bool, ((2:ℝ)^Fintype.card I)⁻¹*
    (16^q*∑ μ : Fin q → M, ‖∏ i, cutSum E σ (c (μ i)) t‖^2)

theorem momentMajorant_nonneg (E : I → ℝ) (c : M → I × I → ℂ) (q : ℕ) (t : ℝ) :
    0 ≤ momentMajorant E c q t := by
  unfold momentMajorant
  positivity

theorem continuous_momentMajorant (E : I → ℝ) (c : M → I × I → ℂ) (q : ℕ) :
    Continuous (momentMajorant E c q) :=
  continuous_finsetSum _ fun σ _ => continuous_const.mul (continuous_const.mul
    (continuous_finsetSum _ fun μ _ =>
      ((continuous_finsetProd _ fun i _ => continuous_cutSum E σ (c (μ i))).norm.pow 2)))

/-- **Moment majorant.** (∑_m |off_m|²)^q is at most the moment majorant. -/
theorem pow_sum_normSq_offSum_le (E : I → ℝ) (c : M → I × I → ℂ) (q : ℕ) (t : ℝ) :
    (∑ m, ‖offSum E (c m) t‖^2)^q ≤ momentMajorant E c q t := by
  have hN : (0:ℝ) < 2^Fintype.card I := by positivity
  have hF : ∑ m, ‖offSum E (c m) t‖^2 ≤
      ∑ σ : I → Bool, ((2:ℝ)^Fintype.card I)⁻¹*(16*∑ m, ‖cutSum E σ (c m) t‖^2) := by
    calc _ ≤ ∑ m, 16/2^Fintype.card I*∑ σ : I → Bool, ‖cutSum E σ (c m) t‖^2 :=
          sum_le_sum fun m _ => normSq_offSum_le E (c m) t
      _ = _ := by
          rw [← mul_sum, sum_comm, mul_sum]
          exact sum_congr rfl fun σ _ => by rw [mul_sum, mul_sum, mul_sum]; ring_nf
  have hw : ∑ _σ : I → Bool, ((2:ℝ)^Fintype.card I)⁻¹ = 1 := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ hN.ne'
  have hJ := Real.pow_arith_mean_le_arith_mean_pow univ (fun _ => ((2:ℝ)^Fintype.card I)⁻¹)
    (fun σ => 16*∑ m, ‖cutSum E σ (c m) t‖^2) (fun _ _ => by positivity) hw
    (fun _ _ => by positivity) q
  calc (∑ m, ‖offSum E (c m) t‖^2)^q
      ≤ (∑ σ : I → Bool, ((2:ℝ)^Fintype.card I)⁻¹*(16*∑ m, ‖cutSum E σ (c m) t‖^2))^q :=
        pow_le_pow_left₀ (by positivity) hF q
    _ ≤ _ := hJ
    _ = _ := by
        unfold momentMajorant
        refine sum_congr rfl fun σ _ => ?_
        rw [mul_pow, sum_pow', Fintype.piFinset_univ]
        congr 2
        exact sum_congr rfl fun μ _ => by rw [norm_prod, ← prod_pow]

/-- **Long-time mean of the majorant.** With maximally projective energies the window
means of the moment majorant converge to a limit at most 16^q (q!)² (∑_m ∑_p |c_{m,p}|²)^q. -/
theorem exists_tendsto_window_majorant {E : I → ℝ} (hE : MaximallyProjectiveEnergy E)
    (c : M → I × I → ℂ) (q : ℕ) (a : ℝ) :
    ∃ l : ℝ, Tendsto (fun T : ℝ => (∫ t in a..T, momentMajorant E c q t)/(T-a)) atTop (𝓝 l) ∧
      l ≤ 16^q*(q.factorial:ℝ)^2*(∑ m, ∑ p, ‖c m p‖^2)^q := by
  have hcut (σ : I → Bool) (μ : Fin q → M) := exists_tendsto_window_cutProd hE σ
    (fun i p => if σ p.1 = true ∧ σ p.2 = false then c (μ i) p else 0)
    (fun i p hp => by by_contra h'; exact hp (if_neg h')) a
  choose l hl hle using hcut
  have hcont (σ : I → Bool) (μ : Fin q → M) :
      Continuous fun t => ‖∏ i, cutSum E σ (c (μ i)) t‖^2 :=
    (continuous_finsetProd _ fun i _ => continuous_cutSum E σ (c (μ i))).norm.pow 2
  refine ⟨∑ σ : I → Bool, ((2:ℝ)^Fintype.card I)⁻¹*(16^q*∑ μ : Fin q → M, l σ μ), ?_, ?_⟩
  · refine (tendsto_finsetSum _ fun σ _ => ((tendsto_finsetSum _ fun μ _ =>
      hl σ μ).const_mul _).const_mul _).congr fun T => ?_
    have hcont2 (σ : I → Bool) : Continuous fun t => ((2:ℝ)^Fintype.card I)⁻¹*
        (16^q*∑ μ : Fin q → M, ‖∏ i, cutSum E σ (c (μ i)) t‖^2) :=
      continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun μ _ => hcont σ μ))
    unfold momentMajorant
    rw [intervalIntegral.integral_finsetSum fun σ _ => (hcont2 σ).intervalIntegrable _ _, sum_div]
    refine sum_congr rfl fun σ _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun μ _ => (hcont σ μ).intervalIntegrable _ _,
      mul_div_assoc, mul_div_assoc, sum_div]
    rfl
  · have hN : (0:ℝ) < 2^Fintype.card I := by positivity
    have hw : ∑ _σ : I → Bool, ((2:ℝ)^Fintype.card I)⁻¹ = 1 := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
      push_cast
      exact mul_inv_cancel₀ hN.ne'
    have hterm (σ : I → Bool) (μ : Fin q → M) :
        l σ μ ≤ (q.factorial:ℝ)^2*∏ i, ∑ p, ‖c (μ i) p‖^2 := by
      refine (hle σ μ).trans (mul_le_mul_of_nonneg_left (prod_le_prod
        (fun i _ => by positivity) fun i _ => sum_le_sum fun p _ => ?_) (by positivity))
      split_ifs
      · exact le_rfl
      · rw [norm_zero, sq, mul_zero]
        positivity
    calc ∑ σ : I → Bool, ((2:ℝ)^Fintype.card I)⁻¹*(16^q*∑ μ : Fin q → M, l σ μ)
        ≤ ∑ σ : I → Bool, ((2:ℝ)^Fintype.card I)⁻¹*
            (16^q*∑ μ : Fin q → M, (q.factorial:ℝ)^2*∏ i, ∑ p, ‖c (μ i) p‖^2) :=
          sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (sum_le_sum fun μ _ => hterm σ μ) (by positivity)) (by positivity)
      _ = ∑ _σ : I → Bool, ((2:ℝ)^Fintype.card I)⁻¹*
            (16^q*((q.factorial:ℝ)^2*(∑ m, ∑ p, ‖c m p‖^2)^q)) := by
          refine sum_congr rfl fun σ _ => ?_
          rw [← mul_sum, sum_pow', Fintype.piFinset_univ]
      _ = _ := by rw [← sum_mul, hw]; ring

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadTail
