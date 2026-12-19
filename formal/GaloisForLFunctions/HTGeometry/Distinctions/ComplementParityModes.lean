import GaloisForLFunctions.HTGeometry.Distinctions.LabelErasure

/-!
# Complement acts by parity on the full eigenspaces

The farthest operator is an involution at balance. Its sign on
a mode is forced by the signs of the frequency differences and
positivity of both the diagonal weight and the shortest count.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Motion

open Finset
open scoped Matrix

variable {X : Type*} [Fintype X] [DecidableEq X] {k i j : ℕ}

theorem sign_forced {a b c d : ℕ} (p : 0 < a) (q : 0 < b) (u : 0 < c)
    {x y : ℂ} (r : x*x = 1) (s : y*y = 1)
    (h : x * a * (y * (b / (c : ℂ))) = d) : x = y := by
  have e : (x*y) * (x*y) = 1 := by
    calc
      _ = x*x*(y*y) := by ring
      _ = 1 := by rw [r,s,one_mul]
  rcases mul_self_eq_one_iff.mp e with z|z
  · exact (mul_right_cancel₀ (show y ≠ 0 from fun t => by
      rw [t,mul_zero] at s; exact zero_ne_one s) (z.trans s.symm))
  have t : x * y * (↑a * ↑b : ℂ) = (d : ℂ) * c := by
    rw [← h, mul_assoc (x * a) (y * _),mul_assoc y,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr u.ne')]
    ring
  rw [z,neg_one_mul] at t
  have l : ((a*b+d*c : ℕ) : ℂ) = 0 := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    exact add_eq_zero_iff_neg_eq.mpr t
  exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt
    (Nat.add_pos_left (Nat.mul_pos p q) (d*c))) l).elim

theorem parity_square (i : ℕ) : (-1 : ℂ)^i * (-1 : ℂ)^i = 1 := by
  rw [← mul_pow,← pow_two,neg_one_sq,one_pow]

variable (b : 2*k = Fintype.card X)
include b

theorem flip_coefficient {a : ℕ → ℂ}
    (e : shell X k ℂ k = mix X k a) (l : i ≤ k) : a i = (-1 : ℂ)^i := by
  obtain ⟨s⟩ := inhabited (X := X) (k := k) (by omega)
  have p := flip_square b
  rw [e,mix_mul b.le,← mix_one X k,mix_eq b.le] at p
  have d := (farthest b (opposite b s) s).mpr rfl
  have h := far_entry b.le l d
  obtain ⟨r,g,u⟩ := root_orientation b.le l
  rw [u,← flip_left b (modes X k i),e,mix_eval b.le l,Matrix.smul_apply,smul_eq_mul,diagonal b.le l] at h
  exact (sign_forced g (mult_pos (by omega)) (Nat.choose_pos (by omega))
    (parity_square _) (p i l) h).symm

theorem flip_spectrum :
    shell X k ℂ k = mix X k (fun i => (-1 : ℂ)^i) := by
  obtain ⟨a,e⟩ := (spectral_iff b.le).mp (radial_shell k).invariant
  exact e.trans ((mix_eq b.le).mpr fun _ l => flip_coefficient b e l)

theorem flip_modes (l : i ≤ k) :
    shell X k ℂ k * modes X k i = (-1 : ℂ)^i • modes X k i := by
  rw [flip_spectrum b,mix_eval b.le l]

theorem opposite_weight (l : i ≤ k) (s t : State X k) :
    modes X k i (opposite b s) t = (-1 : ℂ)^i * modes X k i s t := by
  rw [← flip_left b (modes X k i),flip_modes b l,Matrix.smul_apply,smul_eq_mul]

/-- Signed frequency differences times mode rank count all shortest histories to complements. -/
theorem coupled_count (l : i ≤ k) :
    roots X (others k i) i * (-1 : ℂ)^i * (multiplicity (Fintype.card X) i : ℂ) =
      (((k.factorial ^ 2) * (Fintype.card X).choose k : ℕ) : ℂ) := by
  obtain ⟨s⟩ := inhabited (X := X) (k := k) (by omega)
  have h := far_entry b.le l ((farthest b (opposite b s) s).mpr rfl)
  rw [opposite_weight b l,diagonal b.le l,← mul_assoc,← mul_div_assoc] at h
  rw [Nat.cast_mul]
  exact (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega))))).mp h

#print axioms flip_coefficient
#print axioms flip_spectrum
#print axioms flip_modes
#print axioms opposite_weight
#print axioms coupled_count

end Motion

end GaloisForLFunctions.HTGeometry.Distinctions
