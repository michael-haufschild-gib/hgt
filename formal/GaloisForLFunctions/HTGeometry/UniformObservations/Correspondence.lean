import GaloisForLFunctions.HTGeometry.UniformObservations.ExclusionResponse
import GaloisForLFunctions.HTGeometry.UniformObservations.Calibration

/-!
# From a yes/no rule on the source to its unique complex extension

At each ordered choice the original table and the ordered rule on the
whole completion determine one another. The tests for the latter use
only superposition, endpoint filtering and the unoriented cubic on at
most three sites. The identification includes sources with holes.
-/

open Matrix
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

open LocalTests

namespace Roles

variable {E : Type*} {N : Set (Set E)} (s : Roles N)

theorem table_symmetric (c : Connected N) (e : table s = reverse (table s)) :
    Subsingleton E := by
  have equal : s = s.swap := by
    have a : table s = table s.swap := e.trans (table_swap s).symm
    have r (p q : Roles N) (e : table p = table q) : p = q := by
      have h := (table_admissible p).same (table_admissible q) e.le
      rwa [table_roles, table_roles] at h
    exact r _ _ a
  have same {x y : E} (h : Touch N x y) : x = y := by
    by_contra ne
    exact s.swap_ne ⟨x,y,ne,h⟩ equal.symm
  constructor
  intro x y
  have p := c x y
  induction p with
  | refl => rfl
  | tail _ h ih => exact ih.trans (same h)

variable [Fintype E]

abbrev Product (s : Roles N) := Order.Law s.L s.R

/-- Tests of agreement only at the originally recorded alternatives. -/
def Lifts (T : Rule E) (U : s.Product) : Prop :=
  (Order.Superposes U ∧ Order.Local U ∧ Order.Measured U) ∧
    ∀ a b c d, T a b c d ↔ U (s.event a) (s.event b) (s.event c) = s.event d

theorem lifts_iff (T : Rule E) (U : s.Product) :
    s.Lifts T U ↔ (T = table s ∧ U = triple) ∨
      (T = reverse (table s) ∧ U = Order.rev triple) := by
  rw [Lifts, Order.from_exclusions]
  constructor
  · rintro ⟨rfl|rfl,p⟩
    · exact .inl ⟨funext fun a => funext fun b => funext fun c => funext fun d =>
        propext ((p a b c d).trans (s.event_product a b c d).symm),rfl⟩
    · exact .inr ⟨funext fun a => funext fun b => funext fun c => funext fun d =>
        propext ((p a b c d).trans (s.event_product c b a d).symm),rfl⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨.inl rfl,s.event_product⟩
    · exact ⟨.inr rfl,fun a b c d => s.event_product c b a d⟩

private theorem same_product (c : Connected N) (e : table s = reverse (table s)) :
    (triple : s.Product) = Order.rev triple := by
  have sub := s.table_symmetric c e
  have eq (a b : s.L × s.R) : a = b := by
    obtain ⟨i,hi⟩ := s.row_onto a.1
    obtain ⟨j,hj⟩ := s.row_onto b.1
    obtain ⟨k,hk⟩ := s.col_onto a.2
    obtain ⟨l,hl⟩ := s.col_onto b.2
    exact Prod.ext (hi.symm.trans ((congrArg s.row (sub.elim i j)).trans hj))
      (hk.symm.trans ((congrArg s.col (sub.elim k l)).trans hl))
  exact Order.standard.ext Order.standard.reversed (fun a b d => by rw [eq a d]; rfl)

/-- The ordered yes/no table fixes the entire product on the completion.
It need not be associative on the original alternatives. -/
theorem lift_unique (c : Connected N) (T : Rule E) :
    LocalTests.Maximal N T ↔ ∃! U : s.Product, s.Lifts T U := by
  rw [LocalTests.classification s c]
  constructor
  · rintro (rfl | rfl)
    · refine ⟨triple,(s.lifts_iff _ _).mpr (.inl ⟨rfl,rfl⟩),?_⟩
      intro V p
      rcases (s.lifts_iff _ _).mp p with h|h
      · exact h.2
      · exact h.2.trans (s.same_product c h.1).symm
    · refine ⟨Order.rev triple,(s.lifts_iff _ _).mpr (.inr ⟨rfl,rfl⟩),?_⟩
      intro V p
      rcases (s.lifts_iff _ _).mp p with h|h
      · exact h.2.trans (s.same_product c h.1.symm)
      · exact h.2
  · rintro ⟨U,h,_⟩
    exact ((s.lifts_iff _ _).mp h).imp And.left And.left

theorem restriction_unique (c : Connected N) (U : s.Product) :
    (Order.Superposes U ∧ Order.Local U ∧ Order.Measured U) ↔
      ∃! T, LocalTests.Maximal N T ∧ s.Lifts T U := by
  refine ⟨fun h => ?_, fun ⟨_,p,_⟩ => p.2.1⟩
  have unique (T V) (a : s.Lifts T U) (b : s.Lifts V U) : T = V := by
    funext x y z t
    exact propext ((a.2 x y z t).trans (b.2 x y z t).symm)
  rcases (Order.from_exclusions _).mp h with p|p
  · have a := (s.lifts_iff (table s) U).mpr (.inl ⟨rfl,p⟩)
    exact ⟨_,⟨table_maximal _,a⟩,fun _ b => unique _ _ b.2 a⟩
  · have a := (s.lifts_iff (reverse (table s)) U).mpr (.inr ⟨rfl,p⟩)
    exact ⟨_,⟨(LocalTests.classification s c).mpr (.inr rfl),a⟩,fun _ b => unique _ _ b.2 a⟩

/-- Each ordered choice acts by one of the two bracketings with exactly
the additive reversal selected by the two-sided reality probes. -/
theorem calibrated_lift (c : Connected N) (a : E) {T : Rule E} {U : s.Product}
    (p : s.Lifts T U) :
    ∃! F : Reversal.Map s.L s.R, s.Tests F ∧ Reversal.UnitAt F (s.row a) (s.col a) ∧
      ((∀ A B C, U A B C = A * F B * C) ∨ (∀ A B C, U A B C = C * F B * A)) := by
  refine ⟨Reversal.adjoint s.L s.R,⟨s.adjoint_tests,Reversal.unit_adjoint _ _,?_⟩,
    fun _ q => (calibrated_iff c a).mp ⟨q.1,q.2.1⟩⟩
  rcases (s.lifts_iff _ _).mp p with h|h
  · rw [h.2]
    exact .inl fun _ _ _ => rfl
  · rw [h.2]
    exact .inr fun _ _ _ => rfl

/-- Recovery is independent of the order, even at arbitrarily high arity. -/
theorem lift_recovery (h : Flag N) {T : Rule E} {U : s.Product} (p : s.Lifts T U)
    (t : Set E) : t ∈ N ↔ U (s.record t) (s.record t) (s.record t) = s.record t := by
  rw [s.recover h]
  rcases (s.lifts_iff _ _).mp p with h|h
  · rw [h.2]
  · rw [h.2]
    rfl

#print axioms lift_unique
#print axioms restriction_unique
#print axioms calibrated_lift
#print axioms lift_recovery

end Roles

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
