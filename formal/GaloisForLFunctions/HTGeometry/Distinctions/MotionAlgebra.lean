import GaloisForLFunctions.HTGeometry.Distinctions.PermutationKernels

/-!
# The support filtration is the polynomial degree filtration

All invariant kernels supported at distances below r are sums of
the first r powers of the elementary change matrix. Up to the
diameter the coefficients are unique. Their extraction uses the
square factorial entry on the outer sphere.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Motion

open Finset

variable {X R : Type*} [DecidableEq X] [Fintype X] [Field R] {k r : ℕ}

def series (X : Type*) [DecidableEq X] [Fintype X] (k : ℕ) (a : ℕ → R) (r : ℕ) :=
  ∑ i ∈ range r, a i • (step X k R ^ i)

def Within (M : Matrix (State X k) (State X k) R) (r : ℕ) :=
  ∀ s t, r ≤ gap s t → M s t = 0

theorem radial_power (i : ℕ) : Radial (step X k R ^ i) :=
  (radial_shell 1).pow i

theorem radial_series (a : ℕ → R) (r : ℕ) : Radial (series X k a r) := by
  intro s t u v h
  rw [series,Matrix.sum_apply,Matrix.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [Matrix.smul_apply,Matrix.smul_apply,radial_power i h]

theorem series_within (a : ℕ → R) (r : ℕ) : Within (series X k a r) r := by
  intro s t h
  rw [series,Matrix.sum_apply]
  apply sum_eq_zero
  intro i l
  rw [Matrix.smul_apply,no_shorter s t (lt_of_lt_of_le (mem_range.mp l) h),smul_zero]

theorem series_succ (X : Type*) [DecidableEq X] [Fintype X] (k : ℕ) (a : ℕ → R) (r : ℕ) :
    series X k a (r + 1) = series X k a r + a r • (step X k R ^ r) :=
  sum_range_succ _ _

theorem series_edge (a : ℕ → R) (s t : State X k) (h : gap s t = r) :
    series X k a (r + 1) s t = a r * ((r.factorial ^ 2 : ℕ) : R) := by
  rw [series_succ,Matrix.add_apply,series_within a r s t h.ge,zero_add,
    Matrix.smul_apply,shortest s t h,smul_eq_mul]

variable [CharZero R] {M : Matrix (State X k) (State X k) R}

theorem series_faithful (s : State X k) (p : r ≤ k + 1) (q : r ≤ Fintype.card X - k + 1)
    {a b : ℕ → R} (e : series X k a r = series X k b r) :
    ∀ i < r, a i = b i := by
  induction r with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ r ih =>
    obtain ⟨t,d⟩ := realized s (Nat.le_of_succ_le_succ p) (Nat.le_of_succ_le_succ q)
    have h := congrArg (fun K : Matrix (State X k) (State X k) R => K s t) e
    rw [series_edge a s t d,series_edge b s t d] at h
    have f : a r = b r := mul_right_cancel₀
      (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.factorial_ne_zero _))) h
    rw [series_succ,series_succ,f] at e
    intro i l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|u
    · exact f
    exact ih (by omega) (by omega) (add_right_cancel e) i u

/-- The leading coefficient is the outer entry per shortest history. -/
theorem leading (h : Radial M) (r : ℕ) :
    ∃ c : R, ∀ s t, gap s t = r → M s t = c * ((r.factorial ^ 2 : ℕ) : R) := by
  by_cases v : ∃ s t : State X k, gap s t = r
  · obtain ⟨u,w,l⟩ := v
    refine ⟨M u w / ((r.factorial ^ 2 : ℕ) : R),fun s t p => ?_⟩
    exact (h (p.trans l.symm)).trans (div_mul_cancel₀ _
      (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.factorial_ne_zero _)))).symm
  exact ⟨0,fun s t p => (v ⟨s,t,p⟩).elim⟩

theorem polynomial (h : Radial M) (m : Within M r) : ∃ a, M = series X k a r := by
  induction r generalizing M with
  | zero =>
    refine ⟨fun _ => 0,?_⟩
    rw [series,sum_range_zero]
    exact Matrix.ext fun s t => m s t (Nat.zero_le _)
  | succ r ih =>
    obtain ⟨c,g⟩ := leading h r
    let N := M - c • (step X k R ^ r)
    have n : Radial N := by
      intro s t u v e
      unfold N
      rw [Matrix.sub_apply,Matrix.sub_apply,Matrix.smul_apply,
        Matrix.smul_apply,h e,radial_power r e]
    have w : Within N r := by
      intro s t l
      unfold N
      rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
      rcases Nat.eq_or_lt_of_le l with q|q
      · rw [g s t q.symm,shortest s t q.symm,sub_self]
      rw [m s t q,no_shorter s t q,mul_zero,sub_zero]
    obtain ⟨a,f⟩ := ih n w
    let b := fun i => if i = r then c else a i
    have d : series X k b r = series X k a r := by
      apply sum_congr rfl
      intro i l
      rw [show b i = a i from if_neg (Nat.ne_of_lt (mem_range.mp l))]
    refine ⟨b,?_⟩
    rw [series_succ,d,show b r = c from if_pos rfl,← f]
    exact (sub_add_cancel _ _).symm

theorem filtered_iff :
    Invariant M ∧ Within M r ↔ ∃ a, M = series X k a r := by
  refine ⟨fun h => polynomial (invariant_iff.mp h.1) h.2,?_⟩
  rintro ⟨a,rfl⟩
  exact ⟨(radial_series _ _).invariant,series_within _ _⟩

theorem full_algebra :
    Invariant M ↔ ∃ a, M = series X k a (min k (Fintype.card X - k) + 1) := by
  rw [← filtered_iff]
  refine ⟨fun h => ⟨h,fun s t l => ?_⟩,And.left⟩
  have p := gap_le s t
  have q := gap_bound s t
  omega

#print axioms series_edge
#print axioms series_faithful
#print axioms leading
#print axioms polynomial
#print axioms filtered_iff
#print axioms full_algebra

end Motion

end GaloisForLFunctions.HTGeometry.Distinctions
