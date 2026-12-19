import GaloisForLFunctions.HTGeometry.Distinctions.ImplicationAndReversal

/-!
# Every elementary loss gives an order involution

The elementary case always respects implication. Conversely,
every order involution gives a language whose strongest
expressible consequence is the union of a statement and its
image. The two constructions are inverse.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

variable {a p q : B}

open scoped symmDiff

theorem Small.binary (s : Small r) : (forget r).Binary := by
  rw [← Loss.binary,monotone_two]
  intro x y d
  by_cases a : (forget r).Keeps x
  · rw [a.eq]; exact le_sup_of_le_left inf_le_left
  by_cases b : (forget r).Keeps y
  · rw [b.eq]; exact le_sup_of_le_right inf_le_right
  have t := (s.halves a).2
  have k := (s.halves b).1
  have e := (t.le_iff_eq k.ne_bot).mp (inf_le_inf_left _ d.le_compl_left)
  have h : r ≤ x ⊔ y := with_alternative.mpr (e.ge.trans inf_le_right)
  exact inf_le_of_left_le (by
    rw [range,forget_cross a]
    exact sup_le le_sup_left h)

theorem elementary_binary (a : IsAtom u) : u.Binary := by
  obtain ⟨r,rfl,_⟩ := unique_region a
  exact (minimal_small a).binary

def reverseEquiv (u : Loss B) : Equiv.Perm B :=
  ⟨u.turn,u.turn,u.reversal,u.reversal⟩

def Binary.orderIso (h : u.Binary) : B ≃o B :=
  u.reverseEquiv.toOrderIso (binary.mpr h) (binary.mpr h)

theorem Binary.acts (h : u.Binary) (x : B) : h.orderIso x = u.turn x := rfl

theorem order_neg (e : B ≃o B) (x : B) : e xᶜ = (e x)ᶜ := by
  have k : IsCompl (e x) (e xᶜ) := IsCompl.of_eq
    (by rw [← e.map_inf,inf_compl_eq_bot,e.map_bot])
    (by rw [← e.map_sup,sup_compl_eq_top,e.map_top])
  exact k.compl_eq.symm

theorem induces (e : B ≃o B) (h : Function.Involutive e) : Reversal e := by
  refine ⟨order_neg e,fun x => ?_,fun x y a => sup_le_sup (e.monotone a) a⟩
  rw [Envelope,e.map_sup,h x,sup_comm]

theorem order_involution (e : B ≃o B) :
    Function.Involutive e ↔ ∃! u : Loss B, u.turn = e := by
  rw [← recognition]
  exact ⟨induces e,Reversal.involutive⟩

theorem order_iff : u.Binary ↔ ∃! e : B ≃o B, ∀ x, e x = u.turn x := by
  constructor
  · intro h
    exact ⟨h.orderIso,h.acts,fun e k => OrderIso.ext (funext fun x => (k x).trans (h.acts x).symm)⟩
  rintro ⟨e,k,_⟩
  exact binary.mp (fun x y a => by rw [← k,← k]; exact e.monotone a)

end Loss

#print axioms Loss.Small.binary
#print axioms Loss.elementary_binary
#print axioms Loss.Binary.orderIso
#print axioms Loss.order_neg
#print axioms Loss.induces
#print axioms Loss.order_involution
#print axioms Loss.order_iff

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
