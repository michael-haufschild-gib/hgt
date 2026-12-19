import GaloisForLFunctions.HTGeometry.Distinctions.FiniteWindows

/-!
# Witness order on all subproblems

Preservation under fixing, negation and quantification works
on arbitrary index sets. Conversely, single-place interchanges
on these subproblems suffice for all finite interchanges.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Cubes

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable {U V W o : Set I} {j : I}

variable {E F L M N P Q : Set I}

theorem Hereditary.restrict (p : Hereditary C) (A o : Set I) :
    Hereditary (face C A o) := by
  intro B S U h
  obtain ⟨T,⟨⟨_,a⟩,b⟩,_⟩ := h ∅
  have e : face (face C A o) B S = face C (A ∪ B) T := by
    ext V
    constructor
    · rintro ⟨⟨v,i⟩,j⟩
      exact ⟨v,fun k m => m.elim (fun l => (entry k).trans ((entry k).symm (a k l)) (i k l))
        (fun l => (entry k).trans ((entry k).symm (b k l)) (j k l))⟩
    rintro ⟨v,k⟩
    exact ⟨⟨v,fun i l => (entry i).trans (a i l) (k i (.inl l))⟩,
      fun i l => (entry i).trans (b i l) (k i (.inr l))⟩
  rw [e] at h ⊢
  exact p _ _ h

theorem Commuting.negate (p : Commuting C) : Commuting Cᶜ := by
  intro A B n
  have h := congrArg compl (p B A n.symm)
  simpa only [possible,compl_compl] using h.symm

theorem Minor.commutes (m : Minor C H) (p : Commuting C) : Commuting H := by
  induction m with
  | self => exact p
  | all _ A h => rw [← Plan.require_check]; exact Plan.invariant h _
  | some _ B h => rw [← Plan.allow_check]; exact Plan.invariant h _
  | fix _ D o h => exact witness_orders.mpr ((witness_orders.mp h).restrict D o)
  | neg _ h => exact h.negate

def LocalOrders (C : Set (Set I)) :=
  ∀ H, Minor C H → ∀ i j : I, i ≠ j →
    rooms (possible H {j}) {i} = possible (rooms H {i}) {j}

theorem Commuting.localOrders (p : Commuting C) : LocalOrders C :=
  fun _ m _ _ n => m.commutes p _ _ (Set.disjoint_left.mpr (by rintro _ rfl k; exact n k))

theorem LocalOrders.single (p : LocalOrders C) (m : Minor C H) (d : B.Finite) (n : i ∉ B) :
    rooms (possible H B) {i} = possible (rooms H {i}) B := by
  induction B,d using Set.Finite.induction_on with
  | empty => rw [possible_empty,possible_empty]
  | @insert j B _ _ ih =>
    have e : insert j B = B ∪ {j} := by ext; simp
    rw [e,← merge,← merge,p _ (m.some B) i j (fun t => n (.inl t)),ih (fun t => n (.inr t))]

theorem LocalOrders.finite (p : LocalOrders C) (m : Minor C H)
    (a : A.Finite) (b : B.Finite) (n : Disjoint A B) :
    rooms (possible H B) A = possible (rooms H A) B := by
  induction A,a using Set.Finite.induction_on with
  | empty => rw [rooms_empty,rooms_empty]
  | @insert i A _ _ ih =>
    have e : insert i A = A ∪ {i} := by ext; simp
    have h : ∀ ⦃k⦄, k ∈ insert i A → k ∉ B := Set.disjoint_left.mp n
    rw [e,← join,← join,ih (Set.disjoint_left.mpr fun _ l => h (.inr l)),
      p.single (m.all _) b (h (.inl rfl))]

#print axioms Hereditary.restrict
#print axioms Commuting.negate
#print axioms Minor.commutes
#print axioms Commuting.localOrders
#print axioms LocalOrders.single
#print axioms LocalOrders.finite

end Cubes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
