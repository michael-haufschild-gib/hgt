import GaloisForLFunctions.HTGeometry.Thermofield.CollectiveSpectra

/-!
# Spectra first separated by an arbitrary number of copies

Two spectra on three levels are measured against the direct channel.
Write h = (0,4,4L−1). The first spectrum is 4h. The second is either
2h or 2h+(0,0,3). Below L copies the required orders are identical,
including the channel labels of every surviving entry. At L copies
compare one high level and L−1 ground levels with L middle levels.
The original first spectrum decreases by four and the perturbed
second spectrum increases by one.
-/

namespace GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Delayed
noncomputable section

/-- L = k+1. The perturbation δ will be zero or three. -/
def spectra (k δ : ℕ) (a : Bool) (i : Fin 3) : ℕ :=
  (if a then 2 else 4) * (4 * (if i = 1 then 1 else 0) +
    (4*k+3) * (if i = 2 then 1 else 0)) +
    (if a then δ else 0) * (if i = 2 then 1 else 0)

variable {n : ℕ}

def count (u : Fin n → Fin 3) (i : Fin 3) : ℕ :=
  ∑ j, if u j = i then 1 else 0

theorem count_le (u : Fin n → Fin 3) (i : Fin 3) : count u i ≤ n := by
  rw [count,Finset.sum_boole]
  simpa only [Nat.cast_id,Finset.card_univ,Fintype.card_fin] using
    (Finset.card_filter_le Finset.univ (fun j => u j = i))

def diff (u v : Fin n → Fin 3) (i : Fin 3) : ℤ := count u i - (count v i : ℤ)

def base (k : ℕ) (u v : Fin n → Fin 3) : ℤ :=
  4 * diff u v 1 + (4*(k : ℤ)+3) * diff u v 2

theorem total (k δ : ℕ) (u : Fin n → Fin 3) (a : Bool) :
    together (spectra k δ) n a u =
      (if a then 2 else 4) * (4 * count u 1 + (4*k+3) * count u 2) +
        (if a then δ else 0) * count u 2 := by
  simp only [together,spectra,Finset.sum_add_distrib,← Finset.mul_sum,count]

theorem first (k δ : ℕ) (u v : Fin n → Fin 3) :
    (together (spectra k δ) n false u : ℤ) - together (spectra k δ) n false v =
      4 * base k u v := by
  simp only [total, Bool.false_eq_true,if_false,base,diff]
  push_cast
  ring

theorem second (k δ : ℕ) (u v : Fin n → Fin 3) :
    (together (spectra k δ) n true u : ℤ) - together (spectra k δ) n true v =
      2 * base k u v + (δ : ℤ) * diff u v 2 := by
  simp only [total,if_true,base,diff]
  push_cast
  ring

private theorem short_word {k : ℕ} (hn : n ≤ k) (u v : Fin n → Fin 3) :
    let g := base k u v
    let y := diff u v 2
    (0 < g ∧ 0 ≤ y ∧ 3*y ≤ g) ∨ (g < 0 ∧ y ≤ 0 ∧ g ≤ 3*y) ∨ (g = 0 ∧ y = 0) := by
  have hu := count_le u 1
  have hv := count_le v 1
  have h : -(k:ℤ) ≤ diff u v 1 ∧ diff u v 1 ≤ (k:ℤ) := by unfold diff; omega
  dsimp only [base]
  rcases lt_trichotomy (diff u v 2) 0 with hneg | h0 | hpos
  · have he := mul_le_mul_of_nonneg_left (show diff u v 2 ≤ -1 by omega)
      (show 0 ≤ (k:ℤ) by omega)
    rw [mul_neg_one] at he
    rw [add_mul,mul_assoc]
    omega
  · rw [h0,mul_zero]
    omega
  · have he := mul_le_mul_of_nonneg_left (show 1 ≤ diff u v 2 by omega)
      (show 0 ≤ (k:ℤ) by omega)
    rw [mul_one] at he
    rw [add_mul,mul_assoc]
    omega

private theorem interior {k δ : ℕ} (hd : δ = 0 ∨ δ = 3) (hn : n ≤ k) (u v : Fin n → Fin 3) :
    2 * base k u v + (δ : ℤ) * diff u v 2 ≤ max 0 (4 * base k u v) := by
  have hs := short_word hn u v
  rcases hd with rfl | rfl <;> norm_num <;> omega

/-- The same orders on every word pair up to length k. -/
theorem same_orders {k δ : ℕ} (hd : δ = 0 ∨ δ = 3) (hn : n ≤ k) (u v : Fin n → Fin 3) :
    (collective (spectra k δ) u v : ℤ) = max 0 (4 * base k u v) := by
  have H := presents_distance (together (spectra k δ) n) u v
  have a := H.1 false
  have e := first k δ u v
  have f := second k δ u v
  have hi := interior hd hn u v
  change (distance (together (spectra k δ) n) u v : ℤ) = _
  rcases H.2 with h | ⟨a',h⟩
  · omega
  · cases a' with
    | false => omega
    | true => omega

abbrev orders (k δ n : ℕ) := distance (together (spectra k δ) n)

/-- Agreement includes every surviving channel label. -/
theorem same_visibility {k : ℕ} (hn : n ≤ k) (u v : Fin n → Fin 3) (p : Option Bool) :
    weight (together (spectra k 0) n) (orders k 0 n) p u v = 0 ↔
      weight (together (spectra k 3) n) (orders k 3 n) p u v = 0 := by
  rw [orders, orders, (presents_distance _).exposed, (presents_distance _).exposed]
  have e := same_orders (δ := 0) (Or.inl rfl) hn u v
  have f := same_orders (δ := 3) (Or.inr rfl) hn u v
  unfold collective at e f
  cases p with
  | none => simp only [level,e,f]
  | some a =>
    cases a with
    | false => simp only [level,first,e,f]
    | true =>
      simp only [level,second,e,f]
      have hs := short_word hn u v
      norm_num
      omega

/-- The whole normalized zero-temperature observation, including the
unobserved entries and the labels of the mirrors, agrees on short words. -/
theorem same_limits {k : ℕ} (hn : n ≤ k) :
    orders k 0 n = orders k 3 n ∧
    chart (together (spectra k 0) n) (orders k 0 n) 0 =
      chart (together (spectra k 3) n) (orders k 3 n) 0 := by
  constructor
  · funext u v
    exact Int.ofNat_injective ((same_orders (δ := 0) (Or.inl rfl) hn u v).trans
      (same_orders (δ := 3) (Or.inr rfl) hn u v).symm)
  · funext X p
    apply Matrix.ext
    intro u v
    have e := same_visibility hn u v p
    by_cases hw : weight (together (spectra k 0) n) (orders k 0 n) p u v = 0
    · simp only [chart,hw,e.mp hw]
    · simp only [chart, Complex.ofReal_zero,zero_pow hw,zero_pow (mt e.mpr hw)]

def high (k : ℕ) : Fin (k+1) → Fin 3 := fun j => if j = 0 then 2 else 0
def middle (k : ℕ) : Fin (k+1) → Fin 3 := fun _ => 1

theorem witness (k δ : ℕ) :
    (orders k δ (k+1)) (high k) (middle k) = δ - 2 := by
  have h : count (high k) 1 = 0 ∧ count (high k) 2 = 1 ∧
      count (middle k) 1 = k+1 ∧ count (middle k) 2 = 0 := by
    simp [count,high,middle,Fin.sum_univ_succ]
  have a := first k δ (high k) (middle k)
  have b := second k δ (high k) (middle k)
  simp only [base,diff,h.1,h.2.1,h.2.2.1,h.2.2.2] at a b
  push_cast at a b
  ring_nf at a b
  have H := presents_distance (together (spectra k δ) (k+1)) (high k) (middle k)
  have he := H.1 true
  unfold orders
  rcases H.2 with h0 | ⟨p,hp⟩
  · omega
  · cases p <;> omega

/-- At exactly k+1 copies one directed exponent changes from zero to one. -/
theorem delay (k : ℕ) :
    (∀ n ≤ k, orders k 0 n = orders k 3 n ∧
      chart (together (spectra k 0) n) (orders k 0 n) 0 =
        chart (together (spectra k 3) n) (orders k 3 n) 0) ∧
    orders k 0 (k+1) (high k) (middle k) = 0 ∧
    orders k 3 (k+1) (high k) (middle k) = 1 :=
  ⟨fun _ hn => same_limits hn,witness k 0,witness k 3⟩

end
end GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Delayed
