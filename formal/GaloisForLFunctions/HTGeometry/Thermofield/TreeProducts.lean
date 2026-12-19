import GaloisForLFunctions.HTGeometry.Thermofield.TerminalProducts

/-!
# The sharp copy threshold with no calibrated spectrum labels

The product on the named word entries at zero alone suffices.
The middle word can have just two letters. The first and last
can be constant. A common positive factor is undetectable even
with the entire table of limiting channels at every power.
-/

namespace GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree
noncomputable section

variable {ι : Type*} {d e : ι → ι → ℕ} {n m p N : ℕ} {i j k : ι}

variable [Fintype ι]

/-- Word labels and structure constants at zero. -/
def Tables (K : ℕ) (d e : ι → ι → ℕ) :=
  ∀ n ≤ K, product d n = product e n

/-- Only triples with constant first word, two-block middle word
and last word repeating the second letter of that block. -/
def Sparse (K : ℕ) (d e : ι → ι → ℕ) :=
  ∀ (k i j : ι) (m p : ℕ), m+p ≤ K →
    (orders d (m+p) (fun _ => k) (blocks i j m p) +
      orders d (m+p) (blocks i j m p) (fun _ => j) =
      orders d (m+p) (fun _ => k) (fun _ => j) ↔
    orders e (m+p) (fun _ => k) (blocks i j m p) +
      orders e (m+p) (blocks i j m p) (fun _ => j) =
      orders e (m+p) (fun _ => k) (fun _ => j))

theorem Tables.sparse (h : Tables N d e) : Sparse N d e := by
  classical
  intro k i j m p hm
  rw [← product_test,← product_test,h _ hm]

theorem Sparse.tests (hd : Ultra d) (he : Ultra e) (h : Sparse N d e) : Tests N d e := by
  intro k i j m p hm
  rw [← hd.block_wins,← he.block_wins,via_terminal hd.directed,via_terminal he.directed]
  exact h k i j m p hm

theorem Proportional.products (h : Proportional d e) (K : ℕ) : Tables K d e :=
  fun n hn => product_of_output ((through _ _ _).mpr (h.all_labels K) n hn)

theorem sparse_recovery (hd : Ultra d) (he : Ultra e) (hn : 2 ≤ N)
    (bd : ∀ i j, d i j ≤ N) (be : ∀ i j, e i j ≤ N) :
    Sparse (2*N-2) d e ↔ Proportional d e :=
  ⟨fun h => (h.tests hd he).reconstruct hd he hn bd be,fun h => (h.products _).sparse⟩

theorem products_recover (hd : Ultra d) (he : Ultra e) (hn : 2 ≤ N)
    (bd : ∀ i j, d i j ≤ N) (be : ∀ i j, e i j ≤ N) :
    Tables (2*N-2) d e ↔ Proportional d e :=
  ⟨fun h => (sparse_recovery hd he hn bd be).mp h.sparse,fun h => h.products _⟩

theorem sharp_product (hn : 2 ≤ N) :
    (∀ n < 2*N-2, output (fork (N-1)) n = output (fork N) n) ∧
      product (fork (N-1)) (2*N-2) ≠ product (fork N) (2*N-2) := by
  have h := (sharp_output hn).1
  refine ⟨h,fun e => ?_⟩
  have he : Tables (2*N-2) (fork (N-1)) (fork N) := by
    intro n hle
    rcases hle.eq_or_lt with rfl|hlt
    · exact e
    exact product_of_output (h n hlt)
  have h₁ : 1 ≤ N-1 := by omega
  have h₂ : 1 ≤ N := by omega
  exact fork_different (by omega : N-1 ≠ N)
    ((products_recover (fork_ultra h₁) (fork_ultra h₂) hn
      (fun i j => (fork_bound h₁ i j).trans (by omega)) (fork_bound h₂)).mp he)

end
end GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree
