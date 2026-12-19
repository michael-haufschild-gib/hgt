import GaloisForLFunctions.HTGeometry.UniformObservations.Arity
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ProperBudgets

/-!
# Sharp information threshold for predicting joint possibility

If n is at least 2^k, two n-point experiments agree on all counts
through arity k while disagreeing on the very possibility of one joint
reading of k+1 questions. Use the parity experiment and add points with
no positive answers. Below this threshold the same data even recover a
single relabelling valid for the entire family.
-/

open Finset
open HTGeometry.ConstraintRelativity.Budgets
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Compatibility

private abbrev Padded (k n : ℕ) := (Fin k → ZMod 2) ⊕ Fin (n - 2^k)

private def test {k n : ℕ} (a : ZMod 2) (i : Option (Fin k)) : Padded k n → Prop
  | .inl x => parity a i x ≤ 1
  | .inr _ => False

private theorem padded_live {k n : ℕ} (a : ZMod 2) :
    Realized (Padded k n) (test a) ↔ a = 0 := by
  rw [← parity_meets (τ := Fin k)]
  constructor
  · rintro ⟨x, h⟩
    cases x with
    | inl x => exact ⟨x, h⟩
    | inr _ => exact (show False from h none).elim
  · rintro ⟨x, h⟩
    exact ⟨.inl x, h⟩

private theorem padded_agree (k n : ℕ) :
    AgreeThrough k (test (k := k) (n := n) 0) (test (n := n) 1) := by
  intro s hs
  have lt : s.card < Fintype.card (Option (Fin k)) := by
    rw [Fintype.card_option, Fintype.card_fin]
    exact Nat.lt_succ_of_le hs
  obtain ⟨i, hi⟩ := not_forall.mp (fun h => (card_lt_iff_ne_univ s).mp lt (eq_univ_of_forall h))
  obtain ⟨e, he⟩ := parity_marginals (τ := Fin k) 0 1 i
  apply card_equiv (e.sumCongr (Equiv.refl _))
  intro x
  simp only [mem_filter, mem_univ, true_and]
  cases x with
  | inr _ => exact Iff.rfl
  | inl x =>
    have eq (j : Option (Fin k)) (hj : j ∈ s) :
        test (n := n) 0 j (.inl x) ↔ test (n := n) 1 j (.inl (e x)) := by
      have ne : j ≠ i := fun h => hi (h ▸ hj)
      rw [test, test, he j ne x]
    exact forall_congr' fun j => forall_congr' (eq j)

theorem parity_obstruction {n k : ℕ} (large : 2^k ≤ n) :
    ∃ A B : Option (Fin k) → Fin n → Prop, AgreeThrough k A B ∧
      Realized (Fin n) A ∧ ¬ Realized (Fin n) B := by
  have c : Fintype.card (Padded k n) = n := by
    rw [Fintype.card_sum, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin,
      Nat.add_sub_of_le large]
  let e := Fintype.equivFinOfCardEq c
  let R (a : ZMod 2) (i : Option (Fin k)) (x : Fin n) := test a i (e.symm x)
  have same (a : ZMod 2) (s : Finset (Option (Fin k))) :
      jointCount (R a) univ s = jointCount (test (n := n) a) univ s :=
    (isomorphic_iff _ _).mp ⟨e.symm, fun _ _ => Iff.rfl⟩ s
  refine ⟨R 0, R 1, fun s hs => ?_, ?_, ?_⟩
  · rw [same, same]
    exact padded_agree k n s hs
  · obtain ⟨x, hx⟩ := (padded_live (k := k) (n := n) 0).mpr rfl
    exact ⟨e x, fun i => by simp only [R, e.symm_apply_apply]; exact hx i⟩
  · rintro ⟨x, hx⟩
    exact one_ne_zero ((padded_live (k := k) (n := n) 1).mp ⟨e.symm x, hx⟩)

def Identifies (n k : ℕ) : Prop :=
  ∀ (I : Type) (A B : I → Fin n → Prop), AgreeThrough k A B → Isomorphic A B

def Decides (n k : ℕ) : Prop :=
  ∀ (I : Type) (A B : I → Fin n → Prop), AgreeThrough k A B →
    (Realized (Fin n) A ↔ Realized (Fin n) B)

theorem Identifies.decides {n k : ℕ} (h : Identifies n k) : Decides n k := by
  intro I A B c
  obtain ⟨e, he⟩ := h I A B c
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨e x, fun i => (he i x).mp (hx i)⟩
  · rintro ⟨y, hy⟩
    exact ⟨e.symm y, fun i => (he i _).mpr (by rw [e.apply_symm_apply]; exact hy i)⟩

/-- The exact same threshold controls deciding all simultaneous possibilities
and reconstructing every underlying point with all of its answers. -/
theorem sharp_threshold (n k : ℕ) :
    (Identifies n k ↔ n < 2^k) ∧ (Decides n k ↔ n < 2^k) := by
  have good (small : n < 2^k) : Identifies n k := by
    intro I A B agree
    exact recover (by rw [Fintype.card_fin]; exact small) agree
  have bound (h : Decides n k) : n < 2^k := by
    by_contra bad
    obtain ⟨A, B, equal, yes, no⟩ := parity_obstruction (le_of_not_gt bad)
    exact no ((h _ A B equal).mp yes)
  exact ⟨⟨fun h => bound h.decides, good⟩, ⟨bound, fun s => (good s).decides⟩⟩

#print axioms parity_obstruction
#print axioms sharp_threshold

end GaloisForLFunctions.HTGeometry.UniformObservations.Compatibility
