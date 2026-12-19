import GaloisForLFunctions.HTGeometry.UniformObservations.SingleSign

/-!
# Two binary comparisons on one ray

For n labelled alternatives use a uniform pulse with the reference
reversed. Test whether there is at least one compatible partner, then
whether their number reaches the bound for a square. No other
directions in the input space are needed when the thresholds are positive.
-/

open Complex
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Reading

open Mixture Intrinsic

variable {E : Type*} [Fintype E] {N : Set (Set E)} {m : E → E → E}

def height (n t : ℕ) : ℝ := (n : ℝ)^2 - 8*t + 4

/-- A nonpositive threshold is impossible. A single large pulse returns
the constant negative answer in that case. -/
def test (o : E) (t : ℕ) :=
  if 0 < height (Fintype.card E) t then gauge (height (Fintype.card E) t) • pulse o
  else (2 : ℂ) • indicator {o}

theorem test_iff (o : E) (g : Mixes (accepted (returned N))) (t : ℕ) :
    test o t ∈ accepted (returned N) ↔ t ≤ partners N o := by
  obtain ⟨_,h⟩ := g.responds
  have s := pulse_score h.pairs o
  have p := reading_nonneg h (pulse o)
  have u (a : t ≤ partners N o) : 0 < height (Fintype.card E) t ∧
      (returned N (pulse o)).re ≤ height (Fintype.card E) t := by
    have r : (t : ℝ) ≤ partners N o := Nat.cast_le.mpr a
    unfold height
    constructor <;> linarith only [s,p,r]
  refine ⟨fun y => ?_,fun a => ?_⟩
  · by_contra bad
    have r : ((partners N o : ℝ) + 1) ≤ t := by exact_mod_cast Nat.succ_le_of_lt (Nat.not_le.mp bad)
    unfold test at y
    split at y
    · next v =>
      have le := (gauge_test h.pairs _ _ v p).mp y
      unfold height at le
      linarith only [s,r,le]
    have one := y.2.2
    rw [Mixture.single,normSq_ofNat] at one
    norm_num at one
  obtain ⟨v,l⟩ := u a
  rw [test,if_pos v]
  exact (gauge_test h.pairs _ _ v p).mpr l

/-- Minimum perimeter occurs on a square. -/
theorem square_bound (a b d : ℕ) (e : d*d = a*b) : d+d ≤ a+b := by
  have t : (d : ℤ)*d = a*b := by exact_mod_cast e
  by_contra bad
  have u : (a+b : ℕ) < d+d := Nat.not_le.mp bad
  have v : ((a : ℤ)+b)^2 < ((d : ℤ)+d)^2 := by
    have s : (a+b)^2 < (d+d)^2 := by
      nlinarith only [u,Nat.zero_le (a+b)]
    exact_mod_cast s
  nlinarith only [v,t,sq_nonneg ((a : ℤ)-b)]

theorem square_only (a b : ℕ) : a+b ≤ 2 * (a*b).sqrt ↔ a = b := by
  constructor
  · intro u
    let d := (a*b).sqrt
    have v : ((a : ℤ)+b)*((a : ℤ)+b) ≤ (2*d)*(2*d) := by
      exact_mod_cast Nat.mul_le_mul u u
    have w : (d : ℤ)*d ≤ a*b := by exact_mod_cast Nat.sqrt_le (a*b)
    by_contra bad
    have r : (a : ℤ) - b ≠ 0 := by omega
    nlinarith only [v,w,sq_pos_of_ne_zero r]
  rintro rfl
  rw [Nat.sqrt_eq,two_mul]

theorem perimeter (h : Binary.Responds N m) (o : E) :
    Fintype.card h.roles.L + Fintype.card h.roles.R + partners N o = Fintype.card E + 1 := by
  rw [← count h o]
  have q := partition N o
  omega

def boundary (n : ℕ) := n + 1 - 2 * n.sqrt

theorem first_test (o : E) (g : Mixes (accepted (returned N))) :
    test o 1 ∉ accepted (returned N) ↔
      (rejected (accepted (returned N)) o).card + 1 = Fintype.card E := by
  rw [test_iff o g]
  have q := partition N o
  omega

theorem second_test (h : Binary.Responds N m) (o : E) :
    test o (boundary (Fintype.card E)) ∈ accepted (returned N) ↔
      Fintype.card h.roles.L = Fintype.card h.roles.R := by
  rw [test_iff o (closed h),boundary,Nat.sub_le_iff_le_add,← perimeter h o,
    ← square_only,← sizes_product h]
  omega

theorem two_tests (o : E) (g : Mixes (accepted (returned N))) :
    Predicts (accepted (returned N)) o ↔
      test o 1 ∉ accepted (returned N) ∨
      test o (boundary (Fintype.card E)) ∈ accepted (returned N) := by
  obtain ⟨_,h⟩ := g.responds
  rw [Predicts,first_test o g,second_test h o]
  apply or_congr Iff.rfl
  rw [count h o,← sizes_product h]
  constructor
  · intro e
    have t : ((Fintype.card h.roles.L : ℤ)+Fintype.card h.roles.R)^2 =
        4*((Fintype.card h.roles.L : ℤ)*Fintype.card h.roles.R) := by exact_mod_cast e
    have p : ((Fintype.card h.roles.L : ℤ)-Fintype.card h.roles.R)^2 = 0 := by
      linear_combination t
    rw [sq_eq_zero_iff,sub_eq_zero] at p
    exact Int.ofNat_inj.mp p
  intro e
  rw [e]
  ring

#print axioms test_iff
#print axioms square_bound
#print axioms square_only
#print axioms perimeter
#print axioms first_test
#print axioms second_test
#print axioms two_tests

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Reading
