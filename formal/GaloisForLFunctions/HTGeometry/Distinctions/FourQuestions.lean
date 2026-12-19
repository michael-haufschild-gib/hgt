import GaloisForLFunctions.HTGeometry.Distinctions.EntireLayers

/-!
# A coincidence can only occur on four questions

If two disjoint pairs have the same disagreement set, a
fifth question could replace one endpoint without changing
that set. This contradicts distinctness of columns.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

namespace Rows

variable {Q : Type*} {a : Q → Set X} {i j l m p q : Q} {s t : Q → Q} {U V W : Set Q}

open Equiv

def Four (i j p q : Q) :=
  Separate i j p q ∧ ({i,j} : Set Q) ∪ {p,q} = Set.univ

theorem Separate.disjoint (s : Separate i j p q) :
    Disjoint ({i,j} : Set Q) {p,q} := by
  obtain ⟨_,_,l,m,t,k⟩ := s
  rw [Set.disjoint_left]
  rintro z (rfl|rfl) (rfl|rfl) <;> contradiction

theorem Four.count (h : Four i j p q) : Nat.card Q = 4 := by
  rw [← Set.ncard_univ,← h.2,Set.ncard_union_eq h.1.disjoint,
    Set.ncard_pair h.1.1,Set.ncard_pair h.1.2.1]

theorem four_of_count [Finite Q] [Nontrivial Q] (h : Nat.card Q = 4) :
    ∃ i j p q : Q, Four i j p q := by
  obtain ⟨i,j,d⟩ := exists_pair_ne Q
  have t : ({i,j}ᶜ : Set Q).ncard = 2 := by rw [Set.ncard_compl,h,Set.ncard_pair d]
  obtain ⟨p,q,n,e⟩ := Set.ncard_eq_two.mp t
  have b : p ∉ ({i,j} : Set Q) := show p ∈ ({i,j}ᶜ : Set Q) from e.ge (.inl rfl)
  have c : q ∉ ({i,j} : Set Q) := show q ∈ ({i,j}ᶜ : Set Q) from e.ge (.inr rfl)
  refine ⟨i,j,p,q,⟨d,n,fun l => b (.inl l.symm),fun l => c (.inl l.symm),
    fun l => b (.inr l.symm),fun l => c (.inr l.symm)⟩,?_⟩
  rw [← e,Set.union_compl_self]

theorem exhaustive (d : Reduced a) (h : Symmetric a) (l : Separate i j p q)
    (e : split a i j = split a p q) : Four i j p q := by
  refine ⟨l,Set.eq_univ_of_forall fun z => by_contra fun n => ?_⟩
  have zi : z ≠ i := fun r => n (.inl (.inl r))
  have zj : z ≠ j := fun r => n (.inl (.inr r))
  have zp : z ≠ p := fun r => n (.inr (.inl r))
  have zq : z ≠ q := fun r => n (.inr (.inr r))
  obtain ⟨ij,_,ip,iq,_,_⟩ := l
  have g := Set.Subset.antisymm (exchange_order (h i z) e.le)
    (exchange_order (h i z) e.ge)
  rw [swap_apply_left,swap_apply_of_ne_of_ne ij.symm zj.symm,
    swap_apply_of_ne_of_ne ip.symm zp.symm,swap_apply_of_ne_of_ne iq.symm zq.symm,
    ← e,flip a i,flip a z] at g
  exact zi (split_injective d g)

#print axioms Separate.disjoint
#print axioms Four.count
#print axioms four_of_count
#print axioms exhaustive

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
