import GaloisForLFunctions.HTGeometry.Distinctions.BinaryFactorCriterion

/-!
# The ordered Boolean algebra of factors

Map each factor to the part it moves in each parent region.
This is an order isomorphism onto a family of sections closed
under intersection, union and relative complement. In these
coordinates composition of reversals is symmetric difference.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

variable {a p q : B}

open scoped symmDiff

variable {f g : B → B}

abbrev factors (w : Loss B) := {u : Loss B // w.Factor u}

abbrev sections (w : Loss B) := {f : B → B // w.Section f}

def coordinates (w : Loss B) : factors w ≃o sections w where
  toFun a := ⟨_,section_factor.mp a.property⟩
  invFun b := ⟨b.property.induced,section_factor.mpr (by
    rw [b.property.realized]; exact b.property)⟩
  left_inv a := Subtype.ext (doubt_injective (section_factor.mp a.property).realized)
  right_inv b := Subtype.ext b.property.realized
  map_rel_iff' := by intro a b; exact movement_order.symm

theorem coordinates_at (a : factors w) : (coordinates w a).val = a.val.doubt := rfl

theorem Section.component (a : w.Section f) : w.Factor a.induced :=
  section_factor.mpr (by rw [a.realized]; exact a)

theorem Section.lower_bounds (h : w.Section u.doubt) (k : w.Section v.doubt) (z : Loss B) :
    z ≤ (h.inter k).induced ↔ z ≤ u ∧ z ≤ v := by
  simp only [movement_order,(h.inter k).realized,le_inf_iff,forall_and]

theorem Section.upper_bounds (h : w.Section u.doubt) (k : w.Section v.doubt) (z : Loss B) :
    (h.union k).induced ≤ z ↔ u ≤ z ∧ v ≤ z := by
  simp only [movement_order,(h.union k).realized,sup_le_iff,forall_and]

theorem Section.no_common (h : w.Section u.doubt) (k : w.Section v.doubt) :
    Apart u v ↔ ∀ z, z ≤ u → z ≤ v → z = ⊥ := by
  refine ⟨fun p z l m => self_apart.mp ((p.down l).symm.down m),fun t => same_input.mpr ?_⟩
  have b := (h.lower_bounds k _).mp le_rfl
  have e := t _ b.1 b.2
  intro x
  have q := zero.mpr (exact_iff.mp e x)
  rw [(h.inter k).realized] at q
  exact disjoint_iff.mpr q

theorem Section.product (h : w.Section u.doubt) (k : w.Section v.doubt) :
    (h.add k).induced.turn = u.turn ∘ v.turn :=
  ((section_factor.mpr h).sum (section_factor.mpr k)).mpr fun x => congrFun (h.add k).realized x

end Loss

#print axioms Loss.coordinates
#print axioms Loss.Section.component
#print axioms Loss.Section.lower_bounds
#print axioms Loss.Section.upper_bounds
#print axioms Loss.Section.no_common
#print axioms Loss.Section.product

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
