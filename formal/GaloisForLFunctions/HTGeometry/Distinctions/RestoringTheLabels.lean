import GaloisForLFunctions.HTGeometry.Distinctions.CompletingProfiles

/-!
# Every original label returns in the completed order

An order representation of the given items determines a
representation of all the reconstructed labels. Maxima
supply precisely the missing atoms by complementation.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Refinements

variable {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop} {x y z w : X}

namespace Recognition

open Readings Readings.Incidence Readings.Incidence.Changes

variable {B : Type*} [BooleanAlgebra B] {H : Set (Set X)} {e : X ≃ Item B}

open Label

def value (e : X ≃ Item B) : Label R → B
  | bottom => ⊥
  | top => ⊤
  | given x => (e x).val
  | extra p => (e p.val).valᶜ

theorem Fits.atom (h : Fits R e) (p : Maxima R) : IsAtom (e p.val).valᶜ := by
  apply maximal.mp
  intro j t
  obtain ⟨y,rfl⟩ := e.surjective j
  exact congrArg e (p.property y ((h _ _).mpr ((erasures B).order.mp t)))

theorem Fits.maximal_at (h : Fits R e) (a : IsAtom (e x).valᶜ) : ∀ y, R x y → y = x :=
  fun y t => e.injective ((maximal.mpr a) (e y) ((erasures B).order.mpr ((h _ _).mp t)))

theorem Fits.extra_eq (h : Fits R e) (p q : Maxima R) :
    (e p.val).valᶜ ≤ (e q.val).valᶜ ↔ p = q := by
  rw [(h.atom q).le_iff_eq (h.atom p).1,compl_inj_iff,← Subtype.ext_iff,e.injective.eq_iff,
    Subtype.ext_iff]

theorem Fits.comparison (h : Fits R e) (a : Ample B) (i j : Label R) :
    le i j ↔ value e i ≤ value e j := by
  cases i with
  | bottom => exact iff_of_true (bottom_label _) bot_le
  | top =>
    cases j with
    | bottom => exact iff_of_false id (fun p => a.wide_top.1 (le_bot_iff.mp p))
    | top => exact iff_of_true trivial le_rfl
    | given y => exact iff_of_false id (fun p => (e y).property.2 (top_unique p))
    | extra p => exact iff_of_false id (fun t => a.not_top (h.atom p) (top_unique t))
  | given x =>
    cases j with
    | bottom => exact iff_of_false id (fun t => (e x).property.1.1 (le_bot_iff.mp t))
    | top => exact iff_of_true trivial le_top
    | given y => exact h _ _
    | extra p => exact iff_of_false id ((e x).property.1.not_below (h.atom p))
  | extra p =>
    cases j with
    | bottom => exact iff_of_false id (fun t => (h.atom p).1 (le_bot_iff.mp t))
    | top => exact iff_of_true trivial le_top
    | given y =>
      change ¬R y p.val ↔ (e p.val).valᶜ ≤ (e y).val
      rw [atom_membership (h.atom p),compl_compl,h]
      rfl
    | extra q => exact (h.extra_eq p q).symm

theorem Fits.inj (h : Fits R e) (a : Ample B) :
    Function.Injective (value (R := R) e) := by
  intro i j p
  have t := (h.comparison a i j).mpr p.le
  have r := (h.comparison a j i).mpr p.ge
  cases i <;> cases j <;> simp only [le] at t r <;> try contradiction
  · rfl
  · rfl
  · exact congrArg given (e.injective (le_antisymm ((h _ _).mp t) ((h _ _).mp r)))
  · exact congrArg extra t

theorem Fits.onto (h : Fits R e) (a : Ample B) :
    Function.Surjective (value (R := R) e) := by
  intro z
  by_cases n : z = ⊥
  · exact ⟨bottom,n.symm⟩
  by_cases m : z = ⊤
  · exact ⟨top,m.symm⟩
  by_cases q : IsAtom z
  · obtain ⟨x,k⟩ := e.surjective (missing a q)
    have p : (e x).valᶜ = z := (congrArg (fun i : Item B => i.valᶜ) k).trans (compl_compl _)
    exact ⟨extra ⟨x,h.maximal_at (p.symm ▸ q)⟩,p⟩
  obtain ⟨x,k⟩ := e.surjective ⟨z,⟨n,q⟩,m⟩
  exact ⟨given x,congrArg Subtype.val k⟩

def Fits.extension (h : Fits R e) (a : Ample B) : Label R ≃ B :=
  Equiv.ofBijective (value e) ⟨h.inj a,h.onto a⟩

theorem Fits.realizes (h : Fits R e) (a : Ample B) : Realizes R e (h.extension a) :=
  ⟨h.comparison a,rfl,rfl,fun _ => rfl⟩

#print axioms Fits.atom
#print axioms Fits.comparison
#print axioms Fits.inj
#print axioms Fits.onto
#print axioms Fits.realizes

end Recognition

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
