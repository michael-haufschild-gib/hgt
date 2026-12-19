import GaloisForLFunctions.HTGeometry.Distinctions.BinaryEvidence
import GaloisForLFunctions.HTGeometry.Distinctions.RecordGeometry

/-!
# Reversal is equivalent to negative evidence

One positive witness rule already recovers all elementary changes
and the full compatibility test. On this class of tables the following
give exactly the binary tables. These are negative evidence, closure under
disagreement, or free reversal at every minimal information loss.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Records

open Observations Laws

variable {E : Type*} {C : Set (Set E)} {a : Set E}

def Reverses {X : Type*} (U : Set E → Set X) : Prop :=
  ∀ s, Critical U s → Reversible (inverseMin U s)

def Exchangeable (C : Set (Set E)) := ∀ a ∈ C, Reverses (observation C a)

namespace Positive

variable (h : Positive C)
include h

theorem elementary (i : a ∈ C) :
    addresses C a = supports (Quotient.mk (h.read i)) := by
  ext S
  constructor
  · rintro ⟨d,u,rfl⟩
    obtain ⟨x,y,n,k⟩ := Set.ncard_eq_two.mp (h.slots d).property
    have p : link h.slots n = d := h.slots.symm_apply_eq.mpr (Subtype.ext k.symm)
    change (h.slots d).val ∈ supports (Quotient.mk (h.read i))
    rw [k,support_pair,Ne,Quotient.eq,h.related i n,p,not_not]
    exact u
  intro u
  obtain ⟨x,y,j,rfl⟩ := elementary_iff.mp u
  have n : x ≠ y := fun e => j (congrArg _ e)
  have l : link h.slots n ∈ a := by_contra fun k => j (Quotient.sound ((h.related i n).mpr k))
  exact ⟨_,l,congrArg Subtype.val (h.slots.apply_symm_apply (duo n))⟩

theorem reversible (i : a ∈ C) :
    Reverses (observation C a) ↔ Narrow (h.read i) := by
  unfold observation
  rw [h.elementary i,narrow_quotient]
  let f := Quotient.mk (h.read i)
  change (∀ s, Critical (extent (f := f)) s → Reversible (inverseMin extent s)) ↔
    Silent f ∨ First f
  simp only [critical_iff]
  constructor
  · intro u
    by_cases k : Silent f
    · exact .inl k
    exact .inr (first_iff_reversible.mpr ⟨k,u⟩)
  rintro (k|k) s w
  · rcases minimal_iff.mp w with ⟨x,y,_,n,_⟩|⟨x,_,y,_,_,_,n,_⟩ <;>
      exact (n (silent_iff.mp k x y)).elim
  exact (first_iff_reversible.mp k).2 _ w

theorem exchangeable : Exchangeable C ↔ Negative C := by
  rw [h.negative_iff]
  exact forall_congr' fun _ => forall_congr' fun i => h.reversible i

theorem geometry (i : a ∈ C) (v : a.Nonempty) :
    Geometry (observation C a) (alternatives (observation C a)) ↔ Reverses (observation C a) := by
  rw [h.reversible i,narrow_quotient]
  have m : (addresses C a).Nonempty := v.image _
  rw [h.elementary i] at m
  have n := support_nonempty.mp m
  rw [or_iff_right n]
  unfold observation
  rw [h.elementary i]
  refine ⟨fun u => first_iff_exchange.mpr ⟨n,?_⟩,geometry_of_first⟩
  rw [← compatibility]
  exact u.2.2.choose

theorem reversal_algebra : Exchangeable C ↔ ∀ a ∈ C, ∀ b ∈ C, toggle a b ∈ C :=
  h.exchangeable.trans (Blocks.algebra h)

theorem reversal_cuts : Exchangeable C ↔ C = cuts h.slots :=
  h.exchangeable.trans (Blocks.canonical_cuts h)

end Positive

#print axioms Positive.elementary
#print axioms Positive.reversible
#print axioms Positive.exchangeable
#print axioms Positive.geometry
#print axioms Positive.reversal_algebra
#print axioms Positive.reversal_cuts

end Records

end GaloisForLFunctions.HTGeometry.Distinctions
