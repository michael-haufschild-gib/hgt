import GaloisForLFunctions.HTGeometry.Distinctions.FactorProjection

/-!
# Intrinsic product of lower intervals

The lower interval of a combination is the Cartesian product
of the two lower intervals. Neither a multiplication law nor
a decomposition into elementary changes is assumed.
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

abbrev Below (u : Loss B) := {d : Loss B // d ≤ u}

def Apart.projections (h : Apart u v) (p : Below h.combine) : Below u × Below v :=
  (⟨h.left.project p.property,(h.left.components _).2⟩,
   ⟨h.right.project p.property,(h.right.components _).2⟩)

theorem Apart.ordered (h : Apart u v) (p q : Below h.combine) :
    h.projections p ≤ h.projections q ↔ p ≤ q := by
  change h.left.project p.property ≤ h.left.project q.property ∧
    h.right.project p.property ≤ h.right.project q.property ↔ p.val ≤ q.val
  rw [h.left.glb,h.right.glb,and_iff_left (h.left.components _).2,
    and_iff_left (h.right.components _).2]
  exact (h.project_order p.property q.val).symm

theorem Apart.sub (h : Apart u v) (a : Below u) (b : Below v) :
    Apart a.val b.val := ((h.down a.property).symm.down b.property).symm

def Apart.assemble (h : Apart u v) (a : Below u) (b : Below v) : Below h.combine :=
  ⟨(h.sub a b).combine,(h.sub a b).order.mpr
    ⟨a.property.trans h.left.le,b.property.trans h.right.le⟩⟩

theorem Apart.separate (h : Apart u v) (a : Below u) (b : Below v) :
    h.projections (h.assemble a b) = (a,b) := by
  let p := h.assemble a b
  have k (x : B) : p.val.doubt x = a.val.doubt x ⊔ b.val.doubt x := (h.sub a b).full x
  apply Prod.ext
  · change (h.projections p).1 = a
    apply Subtype.ext
    apply doubt_injective
    funext x
    change (h.left.project p.property).doubt x = _
    rw [h.left.regions,k,inf_sup_right,inf_eq_left.mpr (doubt_mono a.property _),
      ((h.symm.down b.property) _ _).eq_bot,sup_bot_eq]
  change (h.projections p).2 = b
  apply Subtype.ext
  apply doubt_injective
  funext x
  change (h.right.project p.property).doubt x = _
  rw [h.right.regions,k,inf_sup_right,inf_eq_left.mpr (doubt_mono b.property _),
    ((h.down a.property) _ _).eq_bot,bot_sup_eq]

def Apart.product (h : Apart u v) : Below h.combine ≃o Below u × Below v :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff h.projections h.ordered)
    (fun p => ⟨_,h.separate p.1 p.2⟩)

end Loss

#print axioms Loss.Apart.ordered
#print axioms Loss.Apart.sub
#print axioms Loss.Apart.assemble
#print axioms Loss.Apart.separate
#print axioms Loss.Apart.product

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
