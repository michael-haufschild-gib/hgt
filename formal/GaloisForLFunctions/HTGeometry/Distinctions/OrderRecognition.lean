import GaloisForLFunctions.HTGeometry.Distinctions.OrderOfCuts
import GaloisForLFunctions.HTGeometry.Distinctions.RecordGeometry

/-!
# Intrinsic recognition of a finite observation order

An unlabelled order suffices. Read the incidences between its extreme
levels. Test generation at both levels and optimality of the intervening
records. These conditions characterize full observation orders on at
least three places. The places are particular elements at the top end
of the order and the record of each element is preserved exactly.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

universe u
variable {P : Type u} [CompleteLattice P] {X E : Type*} {C : Set (Set E)}

def Recognized (P : Type*) [CompleteLattice P] : Prop :=
  IsAtomistic P ∧ IsCoatomistic P ∧ Optimal (records P)

def completeBy (e : E ≃ Slot X) (k : C = cuts e) : Setoid X ≃o Completion C :=
  k.symm ▸ allOrder e

theorem completeBy_at (e : E ≃ Slot X) (k : C = cuts e) (s : Setoid X) :
    (OrderDual.ofDual (completeBy e k s)).val = apart e s := by
  subst C; rfl

/-- The internal source has no externally named coordinates. -/
abbrev Source (P : Type*) [CompleteLattice P] := Place (records P)

theorem source_equiv [Nontrivial X] (f : P ≃o Setoid X) (g : Third X) :
    Nonempty (X ≃ Source P) := by
  unfold Source
  rw [table f]
  exact ⟨places (numbering f) g⟩

variable [Finite (Atom P)]
namespace Recognized
variable (h : Recognized P)

def recover : P ≃o Setoid (Source P) :=
  (completeOrder h.1 h.2.1).trans (completeBy h.2.2.2.1.slots h.2.2.recover).symm

theorem preserve (p : P) : apart h.2.2.2.1.slots (h.recover p) = plot p := by
  have t := completeBy_at h.2.2.2.1.slots h.2.2.recover (h.recover p)
  rw [← t]
  unfold recover
  change (OrderDual.ofDual ((completeBy _ _)
    ((completeBy h.2.2.2.1.slots h.2.2.recover).symm (completeOrder h.1 h.2.1 p)))).val = _
  rw [OrderIso.apply_symm_apply]; rfl

omit [Finite (Atom P)] in
include h in
theorem many : Nontrivial (Source P) := by
  obtain ⟨p,_⟩ := h.2.2.2.2
  obtain ⟨q,n,_⟩ := h.2.2.2.1.1.third p p
  exact ⟨q,p,n⟩

include h in
theorem geometry {p : P} (k : IsCoatom p) :
    Geometry (observation (records P) (plot p))
      (alternatives (observation (records P) (plot p))) := by
  have m : (plot p).Nonempty := by
    by_contra l
    apply k.1
    apply le_antisymm le_top
    apply (plot_iff h.1 _ _).mp
    rw [Set.not_nonempty_iff_eq_empty.mp l]
    exact Set.empty_subset _
  exact h.2.2.geometry ⟨_,.inr k,rfl⟩ m

end Recognized

theorem recognition :
    Recognized P ↔ ∃ X : Type u, Finite X ∧ Nontrivial X ∧ Third X ∧
      Nonempty (P ≃o Setoid X) := by
  refine ⟨fun h => ⟨Source P,inferInstance,h.many,h.2.2.2.1.1.third,⟨h.recover⟩⟩,?_⟩
  rintro ⟨X,h,m,g,⟨f⟩⟩
  refine ⟨atoms_transfer f (atomistic X),coatoms_transfer f (coatomistic X),?_⟩
  rw [table f]
  exact cut_optimal _ g

omit [Finite (Atom P)] in
/-- A record belongs to the internal source exactly when its partition
separates one point from the rest. -/
theorem free_partition [Nontrivial X] (f : P ≃o Setoid X) (p : P) :
    Free (records P) (plot p) ↔ ∃ x : X, f p = questionOf {x} := by
  rw [table f,plot_apart f p,free_iff]
  apply exists_congr
  intro x
  rw [← front_singleton,← apart_question, (apart_injective (numbering f)).eq_iff,eq_comm]

#print axioms completeBy
#print axioms source_equiv
#print axioms Recognized.recover
#print axioms Recognized.preserve
#print axioms Recognized.geometry
#print axioms recognition
#print axioms free_partition

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
