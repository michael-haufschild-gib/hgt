import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.Bounded
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.EdgeAtom
import GaloisForLFunctions.HTGeometry.ConstraintMotiveRelativity.CompactObserverHorizon

/-! # Distance from a bounded factor split to compact operators -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge

open Filter Topology GaloisForLFunctions.HTGeometry LpDiagonal

private theorem cofinite_le : (cofinite : Filter ℕ+) ≤ atTop := by
  have h : Tendsto (fun n : ℕ+ => n) cofinite atTop := by
    apply tendsto_atTop.2
    intro N
    rw [Filter.Eventually,mem_cofinite]
    exact (Set.finite_Iio N).subset fun n hn =>
      (show n < N from lt_of_not_ge (show ¬ N ≤ n from hn))
  exact h

/-- The ordinary split with the same phase, following a diagonal multiplier. -/
private def diagonalSplit (s : ℂ) (c : ℕ+ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hc : ∀ n, ‖c n‖ ≤ M) :
    Gas →L[ℂ] PairGas :=
  (splitIsometry ⟨criticalPhase s,criticalPhase_re s⟩).toContinuousLinearMap.comp (lpDiag c M hM hc)

private theorem compact_diagonalSplit (s : ℂ) (c : ℕ+ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hc : ∀ n, ‖c n‖ ≤ M)
    (hl : Tendsto (fun n => ‖c n‖) atTop (𝓝 0)) : IsCompactOperator (diagonalSplit s c M hM hc) :=
  (isCompactOperator_lpDiag c M hM hc (hl.mono_left cofinite_le)).clm_comp
    (splitIsometry ⟨criticalPhase s,criticalPhase_re s⟩).toContinuousLinearMap

private def basisIndex := Equiv.pnatEquivNat.symm

private theorem basisIndex_limit : Tendsto basisIndex atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop N.val] with k hk
  exact (show N.val ≤ k+1 from hk.trans (Nat.le_succ k))

private theorem distance_lower (μ : Law) (s : ℂ) {d : ℝ}
    (lim : Tendsto (gain μ s) atTop (𝓝 d)) (T : Gas →L[ℂ] PairGas) (hT : ∀ f x, T f x=wave μ s f x)
    (K : Gas →L[ℂ] PairGas) (hK : IsCompactOperator K) : d ≤ ‖T-K‖ := by
  let e := fun k : ℕ => (lp.single 2 (basisIndex k) (1:ℂ) : Gas)
  have he : Orthonormal ℂ e := orthonormal_lp_single_const basisIndex.toEmbedding (fun _ => (1:ℂ))
    (fun _ => norm_one)
  have hk := _root_.HTGeometry.ConstraintMotiveRelativity.tendsto_norm_image_orthonormal K hK he
  have bound (k : ℕ) : gain μ s (basisIndex k) ≤ ‖T-K‖ + ‖K (e k)‖ := by
    have mass := outputMass_eq μ s (basisIndex k)
    change (∑' x, ‖wave μ s (e k) x‖^2) = _ at mass
    simp_rw [← hT] at mass
    rw [← lp_norm_sq_eq_tsum] at mass
    have hn := (sq_eq_sq₀ (norm_nonneg (T (e k))) (gain_nonnegative μ s (basisIndex k))).mp mass
    rw [← hn]
    have hsum := norm_add_le ((T-K) (e k)) (K (e k))
    rw [sub_apply,sub_add_cancel] at hsum
    have cap := (T-K).le_opNorm (e k)
    rw [he.norm_eq_one k,mul_one,sub_apply] at cap
    exact hsum.trans (add_le_add cap le_rfl)
  have h := le_of_tendsto_of_tendsto' (lim.comp basisIndex_limit) (tendsto_const_nhds.add hk) bound
  simpa only [add_zero] using h

/-- A bounded split whose gains approach d differs from d times the critical isometry by a compact
operator. Its least distance from a compact operator is exactly d. -/
theorem compact_distance (μ : Law) (s : ℂ) (h : edge μ * scale (1/2-s.re) ≤ 1) {d : ℝ}
    (lim : Tendsto (gain μ s) atTop (𝓝 d)) (T : Gas →L[ℂ] PairGas) (hT : ∀ f x, T f x=wave μ s f x) :
    IsLeast {v : ℝ | ∃ K : Gas →L[ℂ] PairGas, IsCompactOperator K ∧ ‖T-K‖=v} d := by
  have hd : 0 ≤ d := ge_of_tendsto' lim (gain_nonnegative μ s)
  let c := fun n : ℕ+ => ((gain μ s n - d : ℝ) : ℂ)
  have hc (n : ℕ+) : ‖c n‖ ≤ 1+d := by
    simp only [c,Complex.ofReal_sub]
    exact (norm_sub_le _ _).trans (add_le_add (unit_cap μ s h n)
      (by rw [Complex.norm_real,Real.norm_of_nonneg hd]))
  let K := diagonalSplit s c (1+d) (add_nonneg zero_le_one hd) hc
  have hK : IsCompactOperator K := by
    apply compact_diagonalSplit
    simpa only [c,Complex.norm_real,sub_self,norm_zero] using (lim.sub_const d).norm
  have diff : T-K = (d : ℂ) • (splitIsometry ⟨criticalPhase s,criticalPhase_re s⟩).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro f
    apply lp.ext
    funext x
    change (T f x - split (criticalPhase s) (fun n => c n * f n) x) =
      (d:ℂ)*split (criticalPhase s) f x
    rw [hT,← factor_wave,split,split,split]
    simp only [c,Complex.ofReal_sub]
    ring
  have cap : ‖T-K‖ ≤ d := by
    apply (T-K).opNorm_le_bound hd
    intro f
    rw [diff,smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg hd]
    exact le_of_eq (congrArg (d * ·) ((splitIsometry _).norm_map f))
  refine ⟨⟨K,hK,le_antisymm cap (distance_lower μ s lim T hT K hK)⟩,?_⟩
  rintro v ⟨K',hK',rfl⟩
  exact distance_lower μ s lim T hT K' hK'

theorem boundary_essential_norm (μ : Law) (s : ℂ) (h : edge μ * scale (1/2-s.re) = 1) :
    ∃ T : Gas →L[ℂ] PairGas, (∀ f x, T f x=wave μ s f x) ∧
      IsLeast {v : ℝ | ∃ K : Gas →L[ℂ] PairGas, IsCompactOperator K ∧ ‖T-K‖=v} (atom μ) := by
  obtain ⟨T,hT⟩ := (bounded_iff μ s).mpr h.le
  exact ⟨T,hT,compact_distance μ s h.le (boundary_limit μ s h) T hT⟩

#print axioms boundary_essential_norm
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge
