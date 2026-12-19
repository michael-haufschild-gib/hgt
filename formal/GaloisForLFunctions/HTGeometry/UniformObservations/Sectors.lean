import GaloisForLFunctions.HTGeometry.UniformObservations.Averages

/-!
# Orthogonal sectors from finite observations

Separate the part of each visible space not already visible at any proper
divisor. The resulting projections are pairwise orthogonal, sum to the
identity, and have the same traces as the sizes of the point shells.
-/

open Finset Matrix
open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations

section Inversion

variable {M : Type*} [AddCommGroup M]

/-- Remove all contributions of proper divisors recursively. -/
def isolate (f : ℕ → M) (n : ℕ) : M :=
  Nat.strongRecOn (motive := fun _ => M) n fun k prev =>
    f k - ∑ d ∈ k.properDivisors.attach, prev d.val (Nat.mem_properDivisors.mp d.property).2

theorem isolate_eq (f : ℕ → M) (n : ℕ) :
    isolate f n = f n - ∑ d ∈ n.properDivisors, isolate f d := by
  rw [isolate, Nat.strongRecOn_eq, ← sum_attach n.properDivisors (isolate f)]
  rfl

theorem sum_isolate (f : ℕ → M) {n : ℕ} (hn : n ≠ 0) :
    ∑ i ∈ n.divisors, isolate f i = f n := by
  rw [← Nat.cons_self_properDivisors hn, sum_cons, isolate_eq f n, sub_add_cancel]

theorem divisor_ext {f g : ℕ → M} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ d, d ∣ n → ∑ i ∈ d.divisors, f i = ∑ i ∈ d.divisors, g i) : f n = g n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have w := h n (dvd_refl _)
    have lower : ∑ i ∈ n.properDivisors, f i = ∑ i ∈ n.properDivisors, g i := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨hd, lt⟩ := Nat.mem_properDivisors.mp hi
      exact ih i lt (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)).ne'
        (fun d hdi => h d (dvd_trans hdi hd))
    rw [← Nat.cons_self_properDivisors hn, sum_cons, sum_cons, lower] at w
    exact add_right_cancel w

end Inversion

variable {X : Type*} [Fintype X] {T : Table X} {i j : ℕ}

def sector (T : Table X) : ℕ → Matrix X X ℂ := isolate (visible T)

theorem sector_sum (T : Table X) {d : ℕ} (hd : d ≠ 0) :
    ∑ i ∈ d.divisors, sector T i = visible T d :=
  sum_isolate _ hd

variable [Nonempty X]

theorem Optimal.resolution (h : Optimal T) [DecidableEq X] :
    ∑ i ∈ (Fintype.card X).divisors, sector T i = 1 :=
  (sector_sum T Fintype.card_ne_zero).trans h.visible_full

theorem sector_hermitian (T : Table X) (hi : i ∣ Fintype.card X) :
    (sector T i).IsHermitian := by
  have hi0 := (Nat.pos_of_dvd_of_pos hi Fintype.card_pos).ne'
  apply divisor_ext (f := fun d => (sector T d)ᴴ) (g := sector T) hi0
  intro d hd
  have hd0 := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hi0)).ne'
  rw [← conjTranspose_sum, sector_sum T hd0]
  exact (average_hermitian _ _).eq

theorem sector_trace (T : Table X) (hi : i ∣ Fintype.card X) :
    (sector T i).trace = (i.totient : ℂ) := by
  apply divisor_ext (f := fun d => (sector T d).trace) (g := fun d => (d.totient : ℂ))
    (Nat.pos_of_dvd_of_pos hi Fintype.card_pos).ne'
  intro d hd
  have dn := dvd_trans hd hi
  rw [← trace_sum, sector_sum T (Nat.pos_of_dvd_of_pos dn Fintype.card_pos).ne',
    visible_trace T dn, ← Nat.cast_sum, Nat.sum_totient]

theorem sector_ne_zero (T : Table X) (hi : i ∣ Fintype.card X) : sector T i ≠ 0 := by
  have pos := Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos hi Fintype.card_pos)
  intro z
  have e := sector_trace T hi
  rw [z, trace_zero] at e
  exact Nat.cast_ne_zero.mpr pos.ne' e.symm

theorem Optimal.visible_sector (h : Optimal T) (hi : i ∣ Fintype.card X)
    (hj : j ∣ Fintype.card X) :
    visible T i * sector T j = if j ∣ i then sector T j else 0 := by
  apply divisor_ext (f := fun d => visible T i * sector T d)
    (g := fun d => if d ∣ i then sector T d else 0) (h.uniform hj).pos.ne'
  intro k hk
  have kn := dvd_trans hk hj
  have k0 := (h.uniform kn).pos.ne'
  have g0 := (Nat.gcd_pos_of_pos_left k (h.uniform hi).pos).ne'
  have meet : (k.divisors.filter (· ∣ i)) = (i.gcd k).divisors := by
    ext d
    rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors, Nat.dvd_gcd_iff,
      and_iff_left k0, and_iff_left g0, and_comm]
  rw [← Finset.mul_sum, sector_sum T k0, h.visible_mul hi kn, ← sum_filter, meet,
    sector_sum T g0]

theorem Optimal.sector_mul (h : Optimal T) (hi : i ∣ Fintype.card X)
    (hj : j ∣ Fintype.card X) :
    sector T i * sector T j = if i = j then sector T j else 0 := by
  apply divisor_ext (f := fun d => sector T d * sector T j)
    (g := fun d => if d = j then sector T j else 0) (h.uniform hi).pos.ne'
  intro k hk
  have kn := dvd_trans hk hi
  have k0 := (h.uniform kn).pos.ne'
  rw [← Finset.sum_mul, sector_sum T k0, h.visible_sector kn hj,
    sum_ite_eq' _ j (fun _ => sector T j)]
  simp only [Nat.mem_divisors, k0, ne_eq, not_false_eq_true, and_true]

theorem Optimal.sector_idempotent (h : Optimal T) (hi : i ∣ Fintype.card X) :
    sector T i * sector T i = sector T i := by
  rw [h.sector_mul hi hi, if_pos rfl]

/-- The point orbit and its corresponding orthogonal sector have the same size. -/
theorem Optimal.shell_trace (h : Optimal T) (x : X) (hi : i ∣ Fintype.card X) :
    (sector T i).trace = (shell T x i : ℂ) := by
  rw [h.shell_eq x hi, sector_trace T hi]

#print axioms Optimal.resolution
#print axioms sector_hermitian
#print axioms Optimal.sector_mul
#print axioms Optimal.shell_trace

end GaloisForLFunctions.HTGeometry.UniformObservations
