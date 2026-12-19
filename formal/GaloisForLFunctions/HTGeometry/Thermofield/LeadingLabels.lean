import GaloisForLFunctions.HTGeometry.Thermofield.DistanceRatios
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Tomography by the labels of maximal rows

For each pair of words, retain just the labels of the rows with
maximal difference, including ties and a zero row. A restricted
set of two-block words already recovers all endpoint comparisons.
Positive common rescaling preserves the data at every length.
-/

namespace GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree
noncomputable section

variable {ι : Type*} {d e : ι → ι → ℕ} {n m p N : ℕ} {i j k : ι}

def total (d : ι → ι → ℕ) (u : Fin n → ι) (a : ι) := ∑ j, d (u j) a

def gain (d : ι → ι → ℕ) (u v : Fin n → ι) : Option ι → ℤ
  | none => 0
  | some a => total d u a - (total d v a : ℤ)

def Wins (d : ι → ι → ℕ) (u v : Fin n → ι) (a : Option ι) :=
  ∀ b, gain d u v b ≤ gain d u v a

def Labels (K : ℕ) (d e : ι → ι → ℕ) :=
  ∀ n ≤ K, ∀ (u v : Fin n → ι) a, Wins d u v a ↔ Wins e u v a

/-- Place m copies of i and p copies of j against m+p copies of k. -/
def blocks (i j : ι) (m p : ℕ) : Fin (m+p) → ι :=
  (Sum.elim (fun _ : Fin m => i) (fun _ : Fin p => j)) ∘
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin])).symm

theorem block_total (d : ι → ι → ℕ) (i j : ι) (m p : ℕ) (a : ι) :
    total d (blocks i j m p) a = m * d i a + p * d j a := by
  let f := (Fintype.equivFinOfCardEq (show Fintype.card (Fin m ⊕ Fin p) = m+p by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin])).symm
  let b := Sum.elim (fun _ : Fin m => i) (fun _ : Fin p => j)
  change (∑ l, d (b (f l)) a) = _
  rw [Equiv.sum_comp f (fun x => d (b x) a),Fintype.sum_sum_type]
  simp [b]

theorem block_gain (d : ι → ι → ℕ) (k i j : ι) (m p : ℕ) (a : ι) :
    gain d (fun _ => k) (blocks i j m p) (.some a) = score d k i j m p a := by
  rw [gain,block_total,total,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_id,score]
  omega

theorem Ultra.block_wins (h : Ultra d) (k i j : ι) (m p : ℕ) :
    Wins d (fun _ => k) (blocks i j m p) (.some j) ↔
      score d k i j m p i ≤ score d k i j m p j := by
  constructor
  · intro f
    simpa only [block_gain] using f (.some i)
  intro e b
  cases b with
  | none =>
    rw [block_gain,gain]
    exact (h.nonnegative k i j m p).trans (max_le e le_rfl)
  | some a =>
    rw [block_gain,block_gain]
    exact (h.maximum k i j m p a).trans (max_le e le_rfl)

theorem Labels.tests (h : Labels N d e) (hd : Ultra d) (he : Ultra e) :
    Tests N d e := by
  intro k i j m p hp
  rw [← hd.block_wins,← he.block_wins]
  exact h _ hp _ _ _

theorem total_mul {a b : ℕ} (h : ∀ i j, a * d i j = b * e i j) (u : Fin n → ι) (i : ι) :
    a * total d u i = b * total e u i := by
  rw [total,total,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => h _ _

theorem Proportional.all_labels (h : Proportional d e) (K : ℕ) : Labels K d e := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  intro n _ u v i
  have he (j : Option ι) : (a : ℤ) * gain d u v j = (b : ℤ) * gain e u v j := by
    cases j with
    | none => rw [gain,gain,mul_zero,mul_zero]
    | some j =>
      rw [gain,gain,mul_sub,mul_sub,← Int.natCast_mul,← Int.natCast_mul,
        ← Int.natCast_mul,← Int.natCast_mul,total_mul h,total_mul h]
  unfold Wins
  apply forall_congr'
  intro j
  rw [← mul_le_mul_iff_right₀ (show (0:ℤ) < a by omega),he,he]
  exact mul_le_mul_iff_right₀ (show (0:ℤ) < b by omega)

theorem finite_labels (hd : Ultra d) (he : Ultra e) (hn : 2 ≤ N)
    (bd : ∀ i j, d i j ≤ N) (be : ∀ i j, e i j ≤ N) :
    Labels (2*N-2) d e ↔ Proportional d e :=
  ⟨fun h => (h.tests hd he).reconstruct hd he hn bd be,fun h => h.all_labels _⟩

end
end GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree
