import GaloisForLFunctions.HTGeometry.Distinctions.OrderOfLanguages

/-!
# Recovering composition itself from order

For two factors of the same parent, collect all parts of
either which split with the other. Their least upper bound
is exactly the product of the reversals. This definition
mentions no action and is invariant under all order isomorphisms.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {P Q : Type*} [PartialOrder P] [OrderBot P] [PartialOrder Q] [OrderBot Q]
  {a b c : P}

def RemainderBound (a b c : P) :=
  ∀ z ≤ a, (∃ t, Splits z b t) → z ≤ c

def SumOrder (a b c : P) :=
  ∀ d, c ≤ d ↔ RemainderBound a b d ∧ RemainderBound b a d

theorem split_some (i : P ≃o Q) :
    (∃ t, Splits (i a) (i b) t) ↔ ∃ t, Splits a b t := by
  refine ⟨?_,fun ⟨t,k⟩ => ⟨_,(map_split i).mpr k⟩⟩
  rintro ⟨z,k⟩
  obtain ⟨t,rfl⟩ := i.surjective z
  exact ⟨_,(map_split i).mp k⟩

theorem map_remainder (i : P ≃o Q) :
    RemainderBound (i a) (i b) (i c) ↔ RemainderBound a b c := by
  refine ⟨fun h z l k => i.le_iff_le.mp (h _ (i.monotone l) ((split_some i).mpr k)),fun h z => ?_⟩
  obtain ⟨t,rfl⟩ := i.surjective z
  exact fun l m => i.monotone (h _ (i.le_iff_le.mp l) ((split_some i).mp m))

theorem map_sum (i : P ≃o Q) : SumOrder (i a) (i b) (i c) ↔ SumOrder a b c := by
  constructor
  · intro h d
    simpa only [i.le_iff_le,map_remainder] using h (i d)
  intro h z
  obtain ⟨d,rfl⟩ := i.surjective z
  simpa only [i.le_iff_le,map_remainder] using h d

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

variable {t : Loss B} {C : Type*} [BooleanAlgebra C]

theorem Section.remainder (h : w.Section u.doubt) (k : w.Section v.doubt) (z : Loss B) :
    z ≤ (h.difference k).induced ↔ z ≤ u ∧ z.Apart v := by
  simp only [movement_order,(h.difference k).realized,le_inf_iff,forall_and,
    le_compl_iff_disjoint_right,same_input]

theorem Section.bound (h : w.Section u.doubt) (k : w.Section v.doubt) (z : Loss B) :
    RemainderBound u v z ↔ (h.difference k).induced ≤ z := by
  have e := (h.remainder k _).mp le_rfl
  refine ⟨fun m => m _ e.1 ⟨_,e.2.splits⟩,?_⟩
  exact fun m r l ⟨_,p⟩ => ((h.remainder k _).mpr ⟨l,factors_apart p⟩).trans m

theorem Section.sum (h : w.Section u.doubt) (k : w.Section v.doubt) :
    SumOrder u v (h.add k).induced := by
  intro z
  rw [h.bound k,k.bound h]
  simp only [movement_order,(h.add k).realized,(h.difference k).realized,
    (k.difference h).realized]
  simp only [exclusive,sup_le_iff,forall_and]

theorem product_order (a : w.Factor u) (b : w.Factor v) :
    t.turn = u.turn ∘ v.turn ↔ SumOrder u v t := by
  have h := section_factor.mp a
  have k := section_factor.mp b
  have e := h.product k
  have g := h.sum k
  refine ⟨fun i => ?_,fun i => ?_⟩
  · rw [turn_injective (i.trans e.symm)]
    exact g
  have f := le_antisymm ((i _).mpr ((g _).mp le_rfl)) ((g _).mpr ((i _).mp le_rfl))
  rw [f,e]

theorem transport_factor (i : Loss B ≃o Loss C) : (i w).Factor (i u) ↔ w.Factor u := by
  rw [← central_factor,← central_factor,map_central]

theorem transport_product (i : Loss B ≃o Loss C) (a : w.Factor u) (b : w.Factor v) :
    (i t).turn = (i u).turn ∘ (i v).turn ↔ t.turn = u.turn ∘ v.turn := by
  rw [product_order ((transport_factor i).mpr a) ((transport_factor i).mpr b),
    product_order a b,map_sum]

end Loss

#print axioms Loss.Section.remainder
#print axioms Loss.Section.bound
#print axioms Loss.Section.sum
#print axioms Loss.product_order
#print axioms Loss.transport_factor
#print axioms Loss.transport_product

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
