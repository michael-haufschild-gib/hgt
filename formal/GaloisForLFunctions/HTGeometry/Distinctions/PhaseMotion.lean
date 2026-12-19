import GaloisForLFunctions.HTGeometry.Distinctions.VisibleModes

/-!
# Phase evolution and all marked returns

Integer energies give a multiplicative family of transition
operators. On the unit circle these operators are unitary.
The first two nonzero frequencies decide a marked return,
including the sectors with only one or zero positive modes.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Motion

open Finset
open scoped Matrix

variable {X : Type*} [Fintype X] [DecidableEq X] {k i j : ℕ}

def phase (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) (z : ℂ) :=
  mix X k (fun i => z ^ freq (Fintype.card X) i)

def Returns (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) (z : ℂ) :=
  SameOnQuestions (phase X k z) 1

theorem phase_one (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) :
    phase X k 1 = 1 := by simp only [phase,one_pow,mix_one]

theorem phase_mul (m : 2*k ≤ Fintype.card X) (z w : ℂ) :
    phase X k (z*w) = phase X k z * phase X k w := by
  simp only [phase,mix_mul m,mul_pow]

theorem phase_pow (m : 2*k ≤ Fintype.card X) (z : ℂ) (n : ℕ) :
    phase X k (z^n) = phase X k z ^ n := by
  induction n with
  | zero => rw [pow_zero,phase_one,pow_zero]
  | succ n ih => rw [pow_succ,phase_mul m,ih,pow_succ]

theorem phase_adjoint (z : ℂ) : (phase X k z)ᴴ = phase X k (star z) := by
  simp only [phase,mix_star,star_pow]

theorem phase_unitary (m : 2*k ≤ Fintype.card X) {z : ℂ} (u : star z * z = 1) :
    (phase X k z)ᴴ * phase X k z = 1 ∧ phase X k z * (phase X k z)ᴴ = 1 := by
  rw [phase_adjoint,← phase_mul m,← phase_mul m,mul_comm z,u,phase_one]
  exact ⟨rfl,rfl⟩

theorem full_test (m : 2*k ≤ Fintype.card X) (z : ℂ) :
    phase X k z = 1 ↔ ∀ i ≤ k, z ^ freq (Fintype.card X) i = 1 := by
  rw [phase,← mix_one X k,mix_eq m]

theorem seen_test (m : 2*k ≤ Fintype.card X) (z : ℂ) :
    Returns X k z ↔ ∀ i ≤ k, (2*k ≠ Fintype.card X ∨ Even i) →
      z ^ freq (Fintype.card X) i = 1 := by
  rw [Returns,phase,← mix_one X k,visible_weights m]

theorem strict_return (m : 2*k < Fintype.card X) (z : ℂ) :
    Returns X k z ↔ phase X k z = 1 := by
  rw [seen_test m.le,full_test m.le]
  exact ⟨fun h i l => h i l (.inl m.ne),fun h i l _ => h i l⟩

theorem freq_zero (n : ℕ) : freq n 0 = 0 := zero_mul _
theorem freq_one (n : ℕ) : freq n 1 = n := by rw [freq,one_mul,Nat.add_sub_cancel]
theorem freq_two (n : ℕ) : freq n 2 = 2*(n-1) := by rw [freq,show n+1-2 = n-1 by omega]

theorem even_freq {n : ℕ} (p : Even n) (l : i ≤ n) : Even (freq n i) := by
  rw [freq,Nat.even_mul,Nat.even_iff,Nat.even_iff]
  rw [Nat.even_iff] at p
  omega

variable {z : ℂ} {n : ℕ}

theorem even_power (h : z^2 = 1) (p : Even n) : z^n = 1 := by
  obtain ⟨d,e⟩ := even_iff_two_dvd.mp p
  rw [e,pow_mul,h,one_pow]

theorem odd_collapse (p : ¬Even n) (u : z^n = 1) (h : z^2 = 1) : z = 1 := by
  rw [Nat.even_iff] at p
  have l : n = 2*(n/2)+1 := by omega
  rw [l,pow_succ,pow_mul,h,one_pow,one_mul] at u
  exact u

theorem first_two (p : 1 ≤ n) (u : (z^n)^2 = 1) (h : z ^ freq n 2 = 1) : z^2 = 1 := by
  rw [← pow_mul] at u
  rw [freq_two] at h
  rw [show n*2 = 2*(n-1)+2 by omega,pow_add,h,one_mul] at u
  exact u

theorem marked_return (m : 2*k ≤ Fintype.card X) (z : ℂ) :
    phase X k z = 1 ↔ (0 < k → z ^ Fintype.card X = 1) ∧ (2 ≤ k → z^2 = 1) := by
  rw [full_test m]
  constructor
  · intro h
    have r (l : 0 < k) : z ^ Fintype.card X = 1 := by
      simpa only [freq_one] using h 1 l
    exact ⟨r,fun p => first_two (n := Fintype.card X) (by omega)
      (by rw [r (by omega),one_pow]) (h 2 p)⟩
  rintro ⟨u,h⟩ i l
  by_cases e : i = 0
  · rw [e,freq_zero,pow_zero]
  by_cases a : i = 1
  · rw [a,freq_one,u (by omega)]
  have w := h (by omega)
  by_cases p : Even (Fintype.card X)
  · exact even_power w (even_freq p (by omega))
  rw [odd_collapse p (u (by omega)) w,one_pow]

theorem marked_even (m : 2*k ≤ Fintype.card X) (p : Even (Fintype.card X))
    (l : 2 ≤ k) : phase X k z = 1 ↔ z^2 = 1 := by
  rw [marked_return m]
  exact ⟨fun h => h.2 l,fun h => ⟨fun _ => even_power h p,fun _ => h⟩⟩

theorem marked_odd (m : 2*k ≤ Fintype.card X) (p : ¬Even (Fintype.card X))
    (l : 2 ≤ k) : phase X k z = 1 ↔ z = 1 := by
  refine ⟨fun h => ?_,by rintro rfl; exact phase_one _ _⟩
  obtain ⟨a,b⟩ := (marked_return m z).mp h
  exact odd_collapse p (a (by omega)) (b l)

#print axioms phase_mul
#print axioms phase_pow
#print axioms phase_unitary
#print axioms full_test
#print axioms seen_test
#print axioms strict_return
#print axioms marked_return
#print axioms marked_even
#print axioms marked_odd

end Motion

end GaloisForLFunctions.HTGeometry.Distinctions
