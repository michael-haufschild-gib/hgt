import GaloisForLFunctions.HTGeometry.DisjointPacketSpectrum
import GaloisForLFunctions.HTGeometry.AveragedCentralizerProjectionFloor

/-!
# Commutators with operators on disjoint windows

For a Hermitian Y with spectrum in [lo, hi], the commutator with any G is
at most ‖G‖(hi - lo): subtracting the midpoint of the spectrum does not
change the commutator and leaves an operator of norm (hi - lo)/2.

For Hermitian operators Y_c supported on pairwise disjoint sets of sites,
the eigenvalues of the sum are the sums of one eigenvalue per window. Hence
the spectral widths of the Y_c add up to the spectral width of the sum, at
most twice its norm, and

  ∑_c ‖[G_c, Y_c]‖ ≤ 2 max_c ‖G_c‖ · ‖∑_c Y_c‖.

A window pays for its commutator out of the norm of the whole operator, and
disjoint windows do not pay twice.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
noncomputable section

section Width
variable {w : Type*} [Fintype w] [DecidableEq w]

/-- The commutator with a Hermitian operator is bounded by the width of
its spectrum. -/
theorem norm_commutator_le_width [Nonempty w] {Y : Matrix w w ℂ} (hY : Y.IsHermitian)
    (G : Matrix w w ℂ) {lo hi : ℝ}
    (h : ∀ i, lo ≤ hY.eigenvalues i ∧ hY.eigenvalues i ≤ hi) :
    ‖G*Y-Y*G‖ ≤ ‖G‖*(hi-lo) := by
  obtain ⟨U,hU⟩ : ∃ U : Matrix w w ℂ, U=(hY.eigenvectorUnitary : Matrix w w ℂ) := ⟨_,rfl⟩
  have hUm : U ∈ unitary (Matrix w w ℂ) := by
    rw [hU]
    exact hY.eigenvectorUnitary.2
  have hYU : Y=U*Matrix.diagonal (fun i => (hY.eigenvalues i:ℂ))*star U := by
    rw [hU]
    exact isHermitian_eq_conj_diagonal hY
  obtain ⟨m,hm⟩ : ∃ m : ℝ, m=(lo+hi)/2 := ⟨_,rfl⟩
  have hd : Matrix.diagonal (fun i => (hY.eigenvalues i:ℂ))-(m:ℂ) • (1 : Matrix w w ℂ)=
      Matrix.diagonal (fun i => ((hY.eigenvalues i:ℂ)-(m:ℂ))) := by
    ext i j
    by_cases hij : i=j
    · subst hij
      simp
    · simp [hij]
  have hZ : Y-(m:ℂ) • (1 : Matrix w w ℂ)=
      U*Matrix.diagonal (fun i => ((hY.eigenvalues i:ℂ)-(m:ℂ)))*star U := by
    rw [←hd,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      Unitary.mul_star_self_of_mem hUm,←hYU]
  have hw : 0 ≤ (hi-lo)/2 := by
    have h0 := h (Classical.arbitrary w)
    linarith only [h0.1,h0.2]
  have hZn : ‖Y-(m:ℂ) • (1 : Matrix w w ℂ)‖ ≤ (hi-lo)/2 := by
    rw [hZ,l2_opNorm_unitary_conj_eq hUm,Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg hw).mpr fun i => ?_
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le,hm]
    constructor
    · linarith only [(h i).1]
    · linarith only [(h i).2]
  have hc : G*Y-Y*G=G*(Y-(m:ℂ) • (1 : Matrix w w ℂ))-(Y-(m:ℂ) • (1 : Matrix w w ℂ))*G := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      Matrix.one_mul]
    abel
  rw [hc]
  have h1 := norm_sub_le (G*(Y-(m:ℂ) • (1 : Matrix w w ℂ))) ((Y-(m:ℂ) • (1 : Matrix w w ℂ))*G)
  have h2 := Matrix.l2_opNorm_mul G (Y-(m:ℂ) • (1 : Matrix w w ℂ))
  have h3 := Matrix.l2_opNorm_mul (Y-(m:ℂ) • (1 : Matrix w w ℂ)) G
  rw [mul_comm] at h3
  have h4 := mul_le_mul_of_nonneg_left hZn (norm_nonneg G)
  linarith only [h1,h2,h3,h4]

end Width

section Windows
variable {K : ℕ}

private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

private abbrev Loc (S : Finset (Fin K)) := LocalConfiguration (fun _ : Fin K => Bool) S

private theorem sum_norm_commutator_lift {C : Type*} [DecidableEq C] (S : C → Finset (Fin K))
    (hdisj : ∀ c d, c ≠ d → Disjoint (S c) (S d))
    (B : ∀ c, Matrix (Loc (S c)) (Loc (S c)) ℂ) (hB : ∀ c, (B c).IsHermitian)
    (G : C → Reg K) {g : ℝ} (hG : ∀ c, ‖G c‖ ≤ g) (t : Finset C) :
    ∑ c ∈ t, ‖G c*liftLocalMatrix (S c) (B c)-liftLocalMatrix (S c) (B c)*G c‖ ≤
      2*g*‖∑ c ∈ t, liftLocalMatrix (S c) (B c)‖ := by
  classical
  rcases t.eq_empty_or_nonempty with rfl | ⟨c₀,_⟩
  · simp
  have hg0 : 0 ≤ g := (norm_nonneg _).trans (hG c₀)
  have hmax (c : C) := Finite.exists_max (hB c).eigenvalues
  have hmin (c : C) := Finite.exists_min (hB c).eigenvalues
  choose xp hxp using hmax
  choose xm hxm using hmin
  have hrange := range_eigenvalues_sum_liftLocalMatrix S hdisj B hB t
  -- the sums of the largest and of the smallest eigenvalues are eigenvalues of the sum
  have hp : ∑ c ∈ t, (hB c).eigenvalues (xp c) ≤ ‖∑ c ∈ t, liftLocalMatrix (S c) (B c)‖ := by
    have hmem : ∑ c ∈ t, (hB c).eigenvalues (xp c) ∈
        Set.range (isHermitian_sum_liftLocalMatrix S B hB t).eigenvalues := by
      rw [hrange]
      exact ⟨xp,rfl⟩
    obtain ⟨i,hi⟩ := hmem
    rw [←hi]
    exact (le_abs_self _).trans (abs_eigenvalue_le_l2_opNorm _ i)
  have hm : -‖∑ c ∈ t, liftLocalMatrix (S c) (B c)‖ ≤ ∑ c ∈ t, (hB c).eigenvalues (xm c) := by
    have hmem : ∑ c ∈ t, (hB c).eigenvalues (xm c) ∈
        Set.range (isHermitian_sum_liftLocalMatrix S B hB t).eigenvalues := by
      rw [hrange]
      exact ⟨xm,rfl⟩
    obtain ⟨i,hi⟩ := hmem
    rw [←hi]
    exact (neg_le_neg (abs_eigenvalue_le_l2_opNorm _ i)).trans (neg_abs_le _)
  have hterm (c : C) :
      ‖G c*liftLocalMatrix (S c) (B c)-liftLocalMatrix (S c) (B c)*G c‖ ≤
        g*((hB c).eigenvalues (xp c)-(hB c).eigenvalues (xm c)) := by
    have hb : ∀ i, (hB c).eigenvalues (xm c) ≤
          (isHermitian_liftLocalMatrix (S c) (hB c)).eigenvalues i ∧
        (isHermitian_liftLocalMatrix (S c) (hB c)).eigenvalues i ≤
          (hB c).eigenvalues (xp c) := by
      intro i
      have hmem : (isHermitian_liftLocalMatrix (S c) (hB c)).eigenvalues i ∈
          Set.range (hB c).eigenvalues := by
        rw [←range_eigenvalues_liftLocalMatrix (S c) (hB c)]
        exact ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := hmem
      rw [←hj]
      exact ⟨hxm c j,hxp c j⟩
    have h1 := norm_commutator_le_width (isHermitian_liftLocalMatrix (S c) (hB c)) (G c) hb
    exact h1.trans (mul_le_mul_of_nonneg_right (hG c) (sub_nonneg.mpr (hxm c (xp c))))
  have h5 := mul_le_mul_of_nonneg_left hp hg0
  have h6 := mul_le_mul_of_nonneg_left hm hg0
  calc ∑ c ∈ t, ‖G c*liftLocalMatrix (S c) (B c)-liftLocalMatrix (S c) (B c)*G c‖
      ≤ ∑ c ∈ t, g*((hB c).eigenvalues (xp c)-(hB c).eigenvalues (xm c)) :=
        sum_le_sum fun c _ => hterm c
    _ = g*(∑ c ∈ t, (hB c).eigenvalues (xp c))-g*(∑ c ∈ t, (hB c).eigenvalues (xm c)) := by
        rw [←mul_sum,sum_sub_distrib,mul_sub]
    _ ≤ 2*g*‖∑ c ∈ t, liftLocalMatrix (S c) (B c)‖ := by linarith only [h5,h6]

/-- Hermitian operators on pairwise disjoint windows: their commutators
with operators of norm at most g add up to at most 2g times the norm of
their sum. -/
theorem sum_norm_commutator_le {C : Type*} [DecidableEq C] (S : C → Finset (Fin K))
    (hdisj : ∀ c d, c ≠ d → Disjoint (S c) (S d)) (Y : C → Reg K)
    (hY : ∀ c, (Y c).IsHermitian) (hS : ∀ c, IsSiteSupported (S c) (Y c))
    (G : C → Reg K) {g : ℝ} (hG : ∀ c, ‖G c‖ ≤ g) (t : Finset C) :
    ∑ c ∈ t, ‖G c*Y c-Y c*G c‖ ≤ 2*g*‖∑ c ∈ t, Y c‖ := by
  have hex (c : C) := exists_liftLocalMatrix_of_isSiteSupported (hS c)
  choose B hB using hex
  have hBh (c : C) : (B c).IsHermitian := by
    apply isHermitian_of_isHermitian_liftLocalMatrix (S c)
    rw [←hB c]
    exact hY c
  simp only [hB]
  exact sum_norm_commutator_lift S hdisj B hBh G hG t

end Windows

#print axioms sum_norm_commutator_le
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
