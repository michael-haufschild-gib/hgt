import GaloisForLFunctions.HTGeometry.Distinctions.AgreementInside

/-!
# A change of side cannot pass through the same report

Reports of two samples can be combined by union.
If the two readings both certify a set of values, all
nontrivial transitions incident to it point in the same
direction.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Samples

open Statements.Tests Statements.Tests.Collections

variable {X Y Z I J W : Type*} {x y : X} {a b c d : Z}
  {i j : I} {F : I → X → Z} {f g : X → Z}

variable {A B : Sample X Z} {U V : Set Z} {S : Set X}
  {T : Sample X Z → Set Z} {L : Set (Sample X Z) → Set (Sample X Z)}


theorem Available.turn (h : Available (duo f g) T)
    (p : Owns T f U) (q : Owns T g U)
    (u : report f A ⊆ U) (v : report g A ⊆ U) :
    report f A = report g A := by
  have t {x} (k : x ∈ A) : label f x = label g x := by
    cases x with
    | inl x => exact h.no_internal p q (u ⟨_,k,rfl⟩) (v ⟨_,k,rfl⟩)
    | inr => rfl
  apply Set.Subset.antisymm
  · rintro _ ⟨x,k,rfl⟩
    exact ⟨x,k,(t k).symm⟩
  rintro _ ⟨x,k,rfl⟩
  exact ⟨x,k,t k⟩

theorem report_union (f : X → Z) (A B : Sample X Z) :
    report f (A ∪ B) = report f A ∪ report f B := Set.image_union _ _ _

theorem Owns.forbids_union (q : Owns T g U) (m : report g A = U)
    (s : ¬report f A ⊆ U) : ¬Owns T f (report f A ∪ U) := by
  intro b
  have t : report g (A ∪ reference X U) = U := by
    rw [report_union,m,reference_report]
    exact Set.Subset.antisymm (Set.union_subset (fun _ h => h) fun _ h => h) Set.subset_union_left
  have k : report f (A ∪ reference X U) = report f A ∪ U := by
    rw [report_union,reference_report]
  exact s (Set.subset_union_left.trans ((b _ k).symm.trans (q _ t)).le)

theorem Available.no_turn (h : Available (duo f g) T)
    (p : Owns T f U) (q : Owns T g U)
    (m : report g A = U) (n : report f A ≠ U)
    (r : report f B = U) (s : report g B ≠ U) : False := by
  have l := q.forbids_union m (show ¬report f A ⊆ U from
    fun a => n ((h.turn p q a m.le).trans m))
  have t := p.forbids_union r (show ¬report g B ⊆ U from
    fun a => s ((h.turn p q r.le a).symm.trans r))
  have k := duo_iff.mp h (A ∪ B)
  rw [report_union,report_union,m,r] at k
  have e : U ∪ report g B = report g B ∪ U := Set.ext fun _ => Or.comm
  rw [e] at k
  exact k.elim l t

#print axioms Available.turn
#print axioms report_union
#print axioms Owns.forbids_union
#print axioms Available.no_turn

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
