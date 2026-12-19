import GaloisForLFunctions.HTGeometry.Thermofield.TreeProducts

/-!
# A single copy count suffices

The channel maximizers do not change when both words receive
the same padding. Thus the table at the threshold alone reads
all the ratios. An explicit triple separates the sharp examples.
-/

namespace GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree
noncomputable section

variable {ι : Type*} {d e : ι → ι → ℕ} {n m p N : ℕ} {i j k : ι}


def padded (u : Fin n → ι) (i : ι) (p : ℕ) : Fin (n+p) → ι :=
  (Sum.elim u (fun _ : Fin p => i)) ∘
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin])).symm

theorem padded_total (d : ι → ι → ℕ) (u : Fin n → ι) (i j : ι) (p : ℕ) :
    total d (padded u i p) j = total d u j + p * d i j := by
  let f := (Fintype.equivFinOfCardEq (show Fintype.card (Fin n ⊕ Fin p) = n+p by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin])).symm
  let b := Sum.elim u (fun _ : Fin p => i)
  change (∑ l, d (b (f l)) j) = _
  rw [Equiv.sum_comp f (fun x => d (b x) j),Fintype.sum_sum_type]
  simp [b,total]

theorem padded_wins (d : ι → ι → ℕ) (u v : Fin n → ι) (i : ι) (p : ℕ) (a : Option ι) :
    Wins d (padded u i p) (padded v i p) a ↔ Wins d u v a := by
  have f (b : Option ι) : gain d (padded u i p) (padded v i p) b = gain d u v b := by
    cases b with
    | none => rfl
    | some b =>
      rw [gain,gain,padded_total,padded_total]
      omega
  simp only [Wins,f]

variable [Fintype ι]

theorem one_power_tests (hd : Ultra d) (he : Ultra e) (h : product d N = product e N) :
    Tests N d e := by
  intro k i j m p hm
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [← hd.block_wins,← he.block_wins,← padded_wins d _ _ k q,← padded_wins e _ _ k q]
  exact from_product hd.directed he.directed h _ _ _

theorem one_power (hd : Ultra d) (he : Ultra e) (hn : 2 ≤ N)
    (bd : ∀ i j, d i j ≤ N) (be : ∀ i j, e i j ≤ N) :
    product d (2*N-2) = product e (2*N-2) ↔ Proportional d e :=
  ⟨fun h => (one_power_tests hd he h).reconstruct hd he hn bd be,
    fun h => h.products _ _ le_rfl⟩

/-- Distances 1,L,L on the three letters, including L=1. -/
theorem first_difference {L : ℕ} (hl : 1 ≤ L) (m : ℕ) :
    Wins (fork L) (fun _ => 0) (blocks 2 1 1 m) (.some 1) ↔ 2*L ≤ m+1 := by
  have h := fork_ultra hl
  rw [h.block_wins,h.left,h.right]
  have h₁ : fork L 0 2 = L := by simp [fork]
  have h₂ : fork L 0 1 = 1 := by simp [fork]
  have h₃ : fork L 2 1 = L := by simp [fork]
  rw [h₁,h₂,h₃,mul_one,add_mul,one_mul]
  omega

theorem sharp_words (hn : 2 ≤ N) :
    Wins (fork (N-1)) (fun _ => 0) (blocks 2 1 1 (2*N-3)) (.some 1) ∧
    ¬ Wins (fork N) (fun _ => 0) (blocks 2 1 1 (2*N-3)) (.some 1) := by
  rw [first_difference (by omega : 1 ≤ N-1),first_difference (by omega : 1 ≤ N)]
  omega

end
end GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree
