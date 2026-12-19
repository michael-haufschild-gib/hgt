import GaloisForLFunctions.HTGeometry.Distinctions.FactorCoordinates

/-!
# Every factor splits the entire lower interval

Intersecting the uncertainty of an arbitrary smaller loss
with the region of a factor is again a factor of that smaller
loss. This yields a greatest lower bound even when the full
order has no completeness hypothesis.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c subLoss r s : B} {u v w : Loss B}

namespace Loss

variable {a p q : B}

open scoped symmDiff

variable {f g : B → B}

variable {subLoss : Loss B}

theorem Factor.fragment (h : w.Factor u) (l : v ≤ w) :
    v.Section (fun x => v.doubt x ⊓ u.doubt x) := by
  have t := section_factor.mp h
  refine ⟨fun _ => inf_le_left,
    fun x => (v.keeps_doubt _).meet (weaker.mp l _ (t.2.1 x)),fun x y => ?_⟩
  exact le_inf inf_le_right ((inf_le_inf (show v.doubt x ⊓ u.doubt x ≤ u.doubt x
    from inf_le_right) (doubt_mono l y)).trans (t.2.2 _ _))

def Factor.project (h : w.Factor u) (l : v ≤ w) := (h.fragment l).induced

theorem Factor.regions (h : w.Factor u) (l : v ≤ w) (x : B) :
    (h.project l).doubt x = v.doubt x ⊓ u.doubt x := congrFun (h.fragment l).realized x

theorem Factor.fragment_factor (h : w.Factor u) (l : v ≤ w) : v.Factor (h.project l) :=
  (h.fragment l).component

theorem Factor.glb (h : w.Factor u) (l : v ≤ w) (subLoss : Loss B) :
    subLoss ≤ h.project l ↔ subLoss ≤ v ∧ subLoss ≤ u := by
  simp only [movement_order,h.regions l,le_inf_iff,forall_and]

theorem Factor.components (h : w.Factor u) (l : v ≤ w) :
    h.project l ≤ v ∧ h.project l ≤ u := (h.glb l _).mp le_rfl

theorem Apart.left (h : Apart u v) : h.combine.Factor u := ⟨v,h,rfl⟩

theorem Apart.flip (h : Apart u v) : h.symm.combine = h.combine := by
  exact doubt_injective (funext fun x => by rw [h.full,h.symm.full,sup_comm])

theorem Apart.right (h : Apart u v) : h.combine.Factor v := ⟨u,h.symm,h.flip⟩

theorem Apart.project_order (h : Apart u v) (l : subLoss ≤ h.combine) (e : Loss B) :
    subLoss ≤ e ↔ h.left.project l ≤ e ∧ h.right.project l ≤ e := by
  refine ⟨fun t => ⟨(h.left.components l).1.trans t,(h.right.components l).1.trans t⟩,
    fun ⟨s,t⟩ => movement_order.mpr fun x => ?_⟩
  have k := doubt_mono l x
  rw [h.full] at k
  have a := doubt_mono s x
  have b := doubt_mono t x
  rw [h.left.regions] at a
  rw [h.right.regions] at b
  exact (inf_eq_left.mpr k).ge.trans (by rw [inf_sup_left]; exact sup_le a b)

end Loss

#print axioms Loss.Factor.fragment
#print axioms Loss.Factor.regions
#print axioms Loss.Factor.fragment_factor
#print axioms Loss.Factor.glb
#print axioms Loss.Apart.left
#print axioms Loss.Apart.flip
#print axioms Loss.Apart.right
#print axioms Loss.Apart.project_order

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
