import GaloisForLFunctions.HTGeometry.Distinctions.GapMembership

/-!
# Restoring all divisible regions from the compatibility order

Encode each divisible region by the two-sided regions below
it. A visible region and the whole space have immediate images.
Every other missing region is a coatom, treated by the gap test.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Profiles

variable {p q t : Core B} {e : Core B ≃o Core C}

theorem Dual.image (d : Dual e) (h : Rich B) (x : Regions B) :
    ∃ y : Regions C, ∀ p : Core B, (e p).val ≤ y.val ↔ p.val ≤ x.val := by
  have b := h.transfer e
  by_cases a : x.val = ⊤
  · exact ⟨⟨⊤,b.ample.wide_top⟩,fun _ => iff_of_true le_top (le_top.trans a.ge)⟩
  by_cases k : IsAtom x.valᶜ
  · obtain ⟨r,s,g,t⟩ := h.represents k
    refine ⟨⟨_,b.ample.other (g.transfer e).atom⟩,fun p => ?_⟩
    have z := g.lower d p
    rw [t,compl_compl] at z
    exact z
  let j : Core B := ⟨_,x.property,mt compl_eq_bot.mp a,k⟩
  exact ⟨⟨_,(e j).property.1⟩,fun p => (show e p ≤ e j ↔ p ≤ j from e.le_iff_le)⟩

def Dual.extend (d : Dual e) (h : Rich B) (x : Regions B) : Regions C :=
  (d.image h x).choose

theorem Dual.below (d : Dual e) (h : Rich B) (x : Regions B) (p : Core B) :
    (e p).val ≤ (d.extend h x).val ↔ p.val ≤ x.val :=
  (d.image h x).choose_spec p

theorem Dual.comparison (d : Dual e) (h : Rich B) (x y : Regions B) :
    d.extend h x ≤ d.extend h y ↔ x ≤ y := by
  constructor
  · intro k
    exact (h.dense x.property).mpr fun t m =>
      (d.below h y t).mp (((d.below h x t).mpr m).trans k)
  intro k
  apply ((h.transfer e).dense (d.extend h x).property).mpr
  intro p
  obtain ⟨s,rfl⟩ := e.surjective p
  rw [d.below,d.below]
  exact fun t => t.trans k

theorem Dual.onto (d : Dual e) (h : Rich B) : Function.Surjective (d.extend h) := by
  intro y
  let x := d.symm.extend (h.transfer e) y
  have l (p : Core C) : p.val ≤ (d.extend h x).val ↔ p.val ≤ y.val := by
    obtain ⟨s,rfl⟩ := e.surjective p
    rw [d.below]
    have k := d.symm.below (h.transfer e) y (e s)
    rw [e.symm_apply_apply] at k
    exact k
  have b := h.transfer e
  exact ⟨x,le_antisymm ((b.dense (d.extend h x).property).mpr fun p => (l p).mp)
    ((b.dense y.property).mpr fun p => (l p).mpr)⟩

def Dual.regions (d : Dual e) (h : Rich B) : Regions B ≃o Regions C :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff (d.extend h) (d.comparison h)) (d.onto h)

def Dual.lift (d : Dual e) (h : Rich B) := h.ample.lift (d.regions h)

theorem Dual.acts (d : Dual e) (h : Rich B) (p : Core B) :
    d.lift h p.val = (e p).val := by
  rw [Dual.lift,h.ample.lift_wide _ p.property.1]
  let x : Regions B := ⟨_,p.property.1⟩
  change (d.extend h x).val = (e p).val
  apply le_antisymm _ ((d.below h x p).mpr le_rfl)
  apply ((h.transfer e).dense (d.extend h x).property).mpr
  intro z
  obtain ⟨t,rfl⟩ := e.surjective z
  intro l
  exact e.monotone (show t ≤ p from (d.below h x t).mp l)

#print axioms Dual.image
#print axioms Dual.below
#print axioms Dual.comparison
#print axioms Dual.onto
#print axioms Dual.regions
#print axioms Dual.lift
#print axioms Dual.acts

end Profiles

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
