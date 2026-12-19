import GaloisForLFunctions.HTGeometry.Distinctions.IndecomposableLosses

/-!
# Recognizing the order of divisible statements

A nonzero statement which is not an atom is detected by its
nontrivial forgetting operation. Exactly these give the
indecomposable part of the unlabelled order.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

abbrev Regions (B : Type*) [BooleanAlgebra B] := {x : B // Wide x}

abbrev BasicLoss (B : Type*) [BooleanAlgebra B] := {u : Loss B // Indivisible u}

theorem Wide.up (a : Wide x) (l : x ≤ y) : Wide y := by
  refine ⟨fun k => a.1 (le_bot_iff.mp (l.trans k.le)),fun b => ?_⟩
  exact a.2 (((b.le_iff_eq a.1).mp l).symm ▸ b)

theorem Wide.ne_bot (a : Wide x) : x ≠ ⊥ := a.1

theorem Wide.not_atom (a : Wide x) : ¬IsAtom x := a.2

theorem Wide.not_below (a : Wide x) (b : IsAtom y) : ¬ x ≤ y :=
  fun k => (a.up k).2 b

theorem Wide.le (h : Wide x) : forget x ≤ forget y ↔ x ≤ y :=
  forget_order (wide.mpr h)

theorem Wide.identity (a : Wide x) (b : Wide y) (h : forget x = forget y) : x = y :=
  le_antisymm (a.le.mp h.le) (b.le.mp h.ge)

def regionMap (B : Type*) [BooleanAlgebra B] : Regions B ≃o BasicLoss B :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun x : Regions B =>
    (⟨forget x.val,region_indivisible x.property⟩ : BasicLoss B)) fun x _ => x.property.le)
    (by
      intro u
      obtain ⟨r,h,t⟩ := indivisible_iff.mp u.property
      exact ⟨⟨r,h⟩,Subtype.ext t⟩)

theorem map_indivisible (i : Loss B ≃o Loss C) :
    Indivisible (i u) ↔ Indivisible u := by
  have f : i u ≠ ⊥ ↔ u ≠ ⊥ := by rw [← i.map_bot,Ne,i.injective.eq_iff]
  rw [Indivisible,Indivisible,f]
  refine and_congr_right fun _ => ⟨fun k d a => ?_,fun k z => ?_⟩
  · have t := k _ ((map_central i).mpr a)
    rwa [← i.map_bot,i.injective.eq_iff,i.injective.eq_iff] at t
  obtain ⟨d,rfl⟩ := i.surjective z
  rw [map_central,← i.map_bot,i.injective.eq_iff,i.injective.eq_iff]
  exact k d

def basicMap (i : Loss B ≃o Loss C) : BasicLoss B ≃o BasicLoss C :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun x : BasicLoss B =>
    (⟨i x.val,(map_indivisible i).mpr x.property⟩ : BasicLoss C)) fun _ _ => i.le_iff_le)
    (by
      rintro ⟨y,h⟩
      obtain ⟨z,rfl⟩ := i.surjective y
      exact ⟨⟨z,(map_indivisible i).mp h⟩,rfl⟩)

def regional (i : Loss B ≃o Loss C) : Regions B ≃o Regions C :=
  ((regionMap B).trans (basicMap i)).trans (regionMap C).symm

theorem regional_eq (i : Loss B ≃o Loss C) (s : Regions B) :
    forget (regional i s).val = i (forget s.val) :=
  congrArg Subtype.val ((regionMap C).apply_symm_apply (basicMap i (regionMap B s)))

#print axioms Wide.up
#print axioms Wide.identity
#print axioms regionMap
#print axioms map_indivisible
#print axioms basicMap
#print axioms regional
#print axioms regional_eq

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
