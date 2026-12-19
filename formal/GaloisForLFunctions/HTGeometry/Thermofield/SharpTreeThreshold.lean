import GaloisForLFunctions.HTGeometry.Thermofield.ThreeLeafScores

/-!
# The sharp number of copies for distance ratios

For every N ≥ 2 there are two three-leaf ultrametrics with values
at most N and different distance ratios whose maximizing labels for
all word pairs agree strictly below length 2N−2. That length suffices
for every finite number of leaves.
-/

namespace GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree
noncomputable section

variable {ι : Type*} {d e : ι → ι → ℕ} {n m p N : ℕ} {i j k : ι}

private theorem signed_bound (u v : Fin n → Fin 3) :
    signed u v 0 ≤ n ∧ signed u v 1 ≤ n := by
  have := tally_sum u
  unfold signed
  omega

/-- If the far letter is positive, one of the close letters wins.
If it is negative and the words are short, only the far letter wins. -/
private theorem large_term {L : ℕ} (hn : n < 2*L) (u v : Fin n → Fin 3) :
    let z := signed u v 2
    (z < 0 ∧ 2*((L:ℤ)*z) < -(n:ℤ)) ∨ (z = 0 ∧ (L:ℤ)*z = 0) ∨
      (0 < z ∧ z ≤ (L:ℤ)*z) := by
  have hl : 1 ≤ (L:ℤ) := by omega
  rcases lt_trichotomy (signed u v 2) 0 with h|h|h
  · have hh := mul_le_mul_of_nonneg_left (show signed u v 2 ≤ -1 by omega)
      (show 0 ≤ (L:ℤ) by omega)
    rw [mul_neg_one] at hh
    exact Or.inl ⟨h,by omega⟩
  · exact Or.inr (Or.inl ⟨h,by rw [h,mul_zero]⟩)
  · have hh := mul_le_mul_of_nonneg_right hl h.le
    rw [one_mul] at hh
    exact Or.inr (Or.inr ⟨h,hh⟩)

theorem fork_hidden {L M : ℕ} (hl : n < 2*L) (hm : n < 2*M)
    (u v : Fin n → Fin 3) (b : Option (Fin 3)) :
    Wins (fork L) u v b ↔ Wins (fork M) u v b := by
  have e := signed_sum u v
  obtain ⟨f,g⟩ := signed_bound u v
  have l := large_term hl u v
  have m := large_term hm u v
  obtain ⟨a,b₁,c⟩ := fork_gains L u v
  obtain ⟨x,y,z⟩ := fork_gains M u v
  rw [winner,winner,a,b₁,c,x,y,z]
  cases b with
  | none => simp only [gain];omega
  | some b =>
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl
    · rw [a,x];omega
    · rw [b₁,y];omega
    · rw [c,z];omega

theorem sharp (hn : 2 ≤ N) :
    Labels (2*N-3) (fork (N-1)) (fork N) ∧
    ¬ Labels (2*N-2) (fork (N-1)) (fork N) := by
  refine ⟨fun n h u v b => fork_hidden (by omega) (by omega) u v b,?_⟩
  have hf := fork_ultra (show 1 ≤ N-1 by omega)
  have hg := fork_ultra (show 1 ≤ N by omega)
  have hb (i j) : fork (N-1) i j ≤ N :=
    (fork_bound (by omega : 1 ≤ N-1) i j).trans (by omega)
  exact mt (finite_labels hf hg hn hb (fork_bound (by omega))).mp
    (fork_different (by omega))

end
end GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree
