import GaloisForLFunctions.HTGeometry.Distinctions.OrderFromSelfIncidences
import GaloisForLFunctions.HTGeometry.Distinctions.EndpointsOfAStep

/-!
# First nonempty diagonals

Minimality is tested by inclusion among sets of items.
Every nonempty diagonal contains two distinct members.
Every least nonempty one comes from an elementary loss.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Readings

open Feasible

variable {S T : Set (Loss B)} {F : Set (Loss C)} {a p q m : B}

variable {i j k : Item B} {e : Item B ≃ Item C} {f : B ≃o C}

namespace Incidence

variable {g : Equiv.Perm (Item B)} {l : B ≃o B} {t : Item B ≃ family B}

variable {f₁ f₂ : B ≃o B} {t' : Item B ≃ family B}

def Primitive {X : Type*} {H : Set (Set X)} (t : X ≃ H) :=
  Symmetric t ∧ (diagonal t).Nonempty ∧
    ∀ s : X ≃ H, Symmetric s → (diagonal s).Nonempty → diagonal s ⊆ diagonal t →
      diagonal t ⊆ diagonal s

theorem marked (h : Ample B) (a : u.Binary) :
    (diagonal (assign a.orderIso)).Nonempty ↔ u ≠ ⊥ := by
  constructor
  · rintro ⟨i,t⟩ e
    exact (self_incidence.mp t).different (stationary.mpr (exact_iff.mp e _))
  intro n
  obtain ⟨x,k⟩ := changes n
  obtain ⟨p,_,g⟩ := moved_part (l := a.orderIso) h u.reversal (mt stationary.mp k)
  exact ⟨_,diagonal_mem g⟩

theorem strict (h : Ample B) (a : u.Binary) (b : v.Binary) (k : u < v) :
    diagonal (assign a.orderIso) ⊂ diagonal (assign b.orderIso) := by
  have e := (marked_order h a b).mpr k.le
  exact ⟨e.inclusion,fun t => k.not_ge
    ((marked_order h b a).mp fun i s => (e i (t s)).symm)⟩

theorem Primitive.atom (h : Ample B) (k : Primitive t) (m : Acts t u) : IsAtom u := by
  obtain ⟨a,rfl⟩ := m
  refine ⟨(marked h a).mp k.2.1,fun v l => by_contra fun n => ?_⟩
  have b := a.down l.le
  have e := strict h b a l
  exact e.2 (k.2.2 _ (assigns (l := b.orderIso) v.reversal) ((marked h b).mpr n) e.1)

theorem at_least_two (k : Symmetric t) (r : (diagonal t).Nonempty) :
    (diagonal t).Nontrivial := by
  obtain ⟨i,e⟩ := r
  have h : Ample B := ⟨_,i.property⟩
  obtain ⟨f,⟨m,_⟩,_⟩ := (classification h).mp k
  rw [assigned m] at e ⊢
  have p := self_incidence.mp e
  refine ⟨_,diagonal_mem p,_,diagonal_mem p.image,fun l => p.different ?_⟩
  exact (compl_inj_iff.mp (congrArg Subtype.val l)).symm

theorem primitive_of_two (k : Symmetric t) (e : (diagonal t).ncard = 2) :
    Primitive t := by
  obtain ⟨i,j,d,c⟩ := Set.ncard_eq_two.mp e
  refine ⟨k,⟨i,by rw [c]; exact .inl rfl⟩,fun s m n p => ?_⟩
  obtain ⟨x,l,y,r,a⟩ := at_least_two m n
  have f := Set.finite_of_ncard_ne_zero (show (diagonal t).ncard ≠ 0 by rw [e]; decide)
  have b : {x,y} ⊆ diagonal s := Set.pair_subset_iff.mpr ⟨l,r⟩
  have z := Set.eq_of_subset_of_ncard_le (b.trans p) (by rw [e,Set.ncard_pair a]) f
  exact z.ge.trans b

#print axioms marked
#print axioms strict
#print axioms Primitive.atom
#print axioms at_least_two
#print axioms primitive_of_two

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
