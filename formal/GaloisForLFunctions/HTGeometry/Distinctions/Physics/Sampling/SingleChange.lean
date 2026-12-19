import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling.Winding
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling.Shift

/-!
# Exact minimax survival change with unrestricted background energies

One marked label has energy given by a signed sum of other energies.
A shift changes the marked energy and leaves all those other labels
fixed. The least possible maximum response depends on the added
phase and the number of summands, allowing arbitrarily many turns.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling

open Real Finset _root_.HTGeometry

variable {X : Type*} {a : X} {S : Finset X} {c E : X → ℝ}
  {A : X → Prop} [DecidablePred A]

/-- The old table obeys the signed relation expressing one missing term. -/
def Missing (a : X) (S : Finset X) (c E : X → ℝ) :=
  E a = ∑ i ∈ S, c i * E i

private theorem sum_midpoint (unit : ∑ i ∈ S, c i = 1) (old : Missing a S c E)
    (t θ : ℝ) :
    (∑ i ∈ S, c i * (t * (E a - E i) + θ)) = θ := by
  calc
    _ = ∑ i ∈ S, ((t * E a + θ) * c i - t * (c i * E i)) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = θ := by
      unfold Missing at old
      rw [sum_sub_distrib,← mul_sum,← mul_sum,unit,← old]
      ring

private theorem nonempty (unit : ∑ i ∈ S, c i = 1) : S.Nonempty :=
  nonempty_iff_ne_empty.mpr (fun h => by
    rw [h,sum_empty] at unit
    exact zero_ne_one unit)

/-- At least one pair reaches the proposed lower bound. -/
theorem forced_change [Fintype X] [DecidableEq X] (yes : A a) (no : ∀ i ∈ S, ¬A i)
    (unit : ∑ i ∈ S, c i = 1) (sign : ∀ i, |c i| = 1) (old : Missing a S c E)
    (r t : ℝ) :
    ∃ i ∈ S, leastChange S.card (t*r/2) ≤
      |survival (pair a i) (perturb E A r) t - survival (pair a i) E t| := by
  obtain ⟨i,b,h⟩ := large_sine (nonempty unit) (fun j => c j * (t * (E a - E j) + t*r/2))
  rw [sum_midpoint unit old,abs_sin_sign (sign i)] at h
  refine ⟨i,b,?_⟩
  rw [pair_survival,pair_survival,cross_change yes (no i b)]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

private theorem wrapped_time (t r : ℝ) (n : ℕ) :
    t * (reduced (t*r/2) / n / t) = reduced (t*r/2) / n := by
  by_cases e : t = 0
  · simp [reduced,e]
  exact mul_div_cancel₀ _ e

/-- A table distributing the residual phase over the unshifted labels. -/
def attainingEnergy (A : X → Prop) [DecidablePred A] (c : X → ℝ) (n : ℕ)
    (r t : ℝ) (i : X) :=
  let u := reduced (t*r/2) / n / t
  if A i then 0 else (n : ℝ) * u - c i * u

/-- Every cross pair has the same absolute response in this background.
All other preparations satisfy the same upper bound. -/
theorem attaining_change [Fintype X] (yes : A a) (no : ∀ i ∈ S, ¬A i)
    (unit : ∑ i ∈ S, c i = 1) (sign : ∀ i, |c i| = 1) (r t : ℝ) :
    let E := attainingEnergy A c S.card r t
    Missing a S c E ∧ ∀ w : X → ℝ, Probability w →
      |survival w (perturb E A r) t - survival w E t| ≤ leastChange S.card (t*r/2) := by
  let n := S.card
  have hn : 0 < n := card_pos.mpr (nonempty unit)
  let θ := t*r/2
  let u := reduced θ / n / t
  let E := attainingEnergy A c S.card r t
  have za (i) (p : A i) : E i = 0 := if_pos p
  have val (i) (p : ¬ A i) : E i = (n : ℝ) * u - c i * u := if_neg p
  refine ⟨?_,fun w hw => cross_bound hw (least_nonnegative θ hn) ?_⟩
  · change Missing a S c E
    rw [Missing,za a yes]
    have row (i) (m : i ∈ S) : c i * E i = ((n : ℝ) * u) * c i - u := by
      have sq : c i * c i = 1 := mul_self_eq_one_iff.mpr ((abs_eq zero_le_one).mp (sign i))
      rw [val i (no i m),mul_sub,← mul_assoc (c i) (c i) u,sq,one_mul,mul_comm]
    rw [sum_congr rfl row,sum_sub_distrib,← mul_sum,unit,mul_one,sum_const,nsmul_eq_mul]
    exact (sub_self _).symm
  intro i j b d
  have phase : t * (E i - E j) + θ =
      c j * (reduced θ / n) + (round (θ / π) : ℝ) * π := by
    have vu : t * u = reduced θ / n := wrapped_time t r n
    have h : (n : ℝ) * (t * u) = reduced θ := by
      rw [vu,mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
    rw [za i b,val j d,← vu]
    calc
      _ = c j * (t * u) + (θ - (n : ℝ) * (t*u)) := by ring
      _ = _ := by rw [h,reduced]; ring
  change |sin θ| * |sin (t * (E i - E j) + θ)| ≤ leastChange n θ
  rw [phase,abs_sin_add_int_mul_pi,abs_sin_sign (sign j),distributed θ hn,leastChange]

#print axioms forced_change
#print axioms attaining_change

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling
