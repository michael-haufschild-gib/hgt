import GaloisForLFunctions.HTGeometry.Thermofield.SharpTreeThreshold
import GaloisForLFunctions.HTGeometry.Thermofield.CollectiveSpectra

/-!
# Channel labels in the zero-temperature limit

Use the distance columns as energy lists, one list shared by all
copies. Two experiments with the same labels have identical limits
exactly when they have the same maximizing rows, even if the orders
factored out in taking the limits differ.
-/

namespace GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree
noncomputable section

variable {ι : Type*} {d e : ι → ι → ℕ} {n m p N : ℕ} {i j k : ι}

def row (d : ι → ι → ℕ) (a i : ι) := d i a

theorem word_gain (d : ι → ι → ℕ) (u v : Fin n → ι) (a : Option ι) :
    gain d u v a = (level (together (row d) n) a u : ℤ) -
      level (together (row d) n) a v := by
  cases a with
  | none => simp [gain,level]
  | some a => rfl

variable [Fintype ι]

abbrev orders (d : ι → ι → ℕ) (n : ℕ) := distance (together (row d) n)

theorem gain_le (d : ι → ι → ℕ) (u v : Fin n → ι) (a : Option ι) :
    gain d u v a ≤ orders d n u v := by
  rw [word_gain]
  cases a with
  | none => simp [level]
  | some a =>
    have := (presents_distance (together (row d) n) u v).1 a
    simp only [level,orders]
    omega

theorem winning (d : ι → ι → ℕ) (u v : Fin n → ι) (a : Option ι) :
    Wins d u v a ↔ weight (together (row d) n) (orders d n) a u v = 0 := by
  have h := presents_distance (together (row d) n)
  rw [orders,h.exposed,← word_gain]
  constructor
  · intro e
    obtain ⟨b,hb⟩ := h.visible u v
    rw [h.exposed,← word_gain] at hb
    exact le_antisymm (gain_le d u v a) (hb ▸ e b)
  intro e b
  rw [e]
  exact gain_le d u v b

/-- The entire limiting chart, without its entrywise orders. -/
def output (d : ι → ι → ℕ) (n : ℕ) :=
  chart (together (row d) n) (orders d n) 0

theorem entry (d : ι → ι → ℕ) (X : Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (a : Option ι) (u v : Fin n → ι) :
    output d n X a u v =
      if weight (together (row d) n) (orders d n) a u v = 0 then X u v else 0 := by
  unfold output chart
  split
  · rename_i he
    rw [he,pow_zero,one_mul]
  · rename_i he
    rw [Complex.ofReal_zero,zero_pow he,zero_mul]

theorem output_iff (d e : ι → ι → ℕ) (n : ℕ) :
    output d n = output e n ↔ ∀ (u v : Fin n → ι) a, Wins d u v a ↔ Wins e u v a := by
  constructor
  · intro he u v a
    have detect (f : ι → ι → ℕ) :
        Wins f u v a ↔ output f n (fun _ _ => 1) a u v = 1 := by
      rw [winning,entry]
      split
      · exact iff_of_true (by assumption) rfl
      · exact iff_of_false (by assumption) zero_ne_one
    rw [detect d,detect e,he]
  intro h
  funext X q
  apply Matrix.ext
  intro u v
  have f := h u v q
  rw [winning,winning] at f
  rw [entry,entry]
  by_cases he : weight (together (row d) n) (orders d n) q u v = 0
  · rw [if_pos he,if_pos (f.mp he)]
  rw [if_neg he,if_neg (mt f.mpr he)]

theorem through (d e : ι → ι → ℕ) (K : ℕ) :
    (∀ n ≤ K, output d n = output e n) ↔ Labels K d e :=
  forall_congr' fun n => forall_congr' fun _ => output_iff _ _ n

theorem recovery (hd : Ultra d) (he : Ultra e) (hn : 2 ≤ N)
    (bd : ∀ i j, d i j ≤ N) (be : ∀ i j, e i j ≤ N) :
    (∀ n ≤ 2*N-2, output d n = output e n) ↔ Proportional d e :=
  (through _ _ _).trans (finite_labels hd he hn bd be)

theorem sharp_output (hn : 2 ≤ N) :
    (∀ n < 2*N-2, output (fork (N-1)) n = output (fork N) n) ∧
      output (fork (N-1)) (2*N-2) ≠ output (fork N) (2*N-2) := by
  have h := (through _ _ _).mpr (sharp hn).1
  refine ⟨fun n he => h n (by omega),fun e => (sharp hn).2 ((through _ _ _).mp ?_)⟩
  intro n he
  rcases he.eq_or_lt with rfl | hlt
  · exact e
  exact h n (by omega)

end
end GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree
