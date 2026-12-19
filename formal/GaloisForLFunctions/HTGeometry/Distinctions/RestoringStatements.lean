import GaloisForLFunctions.HTGeometry.Distinctions.MissingAtoms

/-!
# Restoring the entire algebra from its divisible regions

Complete the map by the forced value at zero and by the
complements of the transported maximal proper regions.
Membership of an atom in an arbitrary region is detected
by a single non-comparison.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Ample

variable (h : Ample B) (i : Regions B ≃o Regions C)

def extend (x : B) : C :=
  if p : Wide x then (i ⟨x,p⟩).val
  else if a : IsAtom x then (i ⟨xᶜ,h.other a⟩).valᶜ else ⊥

theorem extend_wide (p : Wide x) : h.extend i x = (i ⟨x,p⟩).val := by
  rw [extend,dif_pos p]

theorem extend_atom (a : IsAtom x) :
    h.extend i x = (i ⟨xᶜ,h.other a⟩).valᶜ := by
  rw [extend,dif_neg (fun p => p.2 a),dif_pos a]

theorem extend_zero : h.extend i ⊥ = ⊥ := by
  rw [extend,dif_neg (fun p => p.1 rfl),dif_neg (fun a => a.1 rfl)]

theorem carries_atom (a : IsAtom x) : IsAtom (h.extend i x) := by
  rw [h.extend_atom i a,isAtom_compl]
  exact region_coatom i _ (isCoatom_compl.mpr a)

theorem at_atom (a : IsAtom x) (p : Wide y) : h.extend i x ≤ h.extend i y ↔ x ≤ y := by
  rw [atom_membership (h.carries_atom i a),h.extend_atom i a,compl_compl,h.extend_wide i p,
    atom_membership a]
  exact not_congr (show i ⟨y,p⟩ ≤ i ⟨xᶜ,h.other a⟩ ↔ (⟨y,p⟩ : Regions B) ≤ ⟨xᶜ,h.other a⟩ from i.le_iff_le)

theorem extend_mono : Monotone (h.extend i) := by
  intro x y l
  by_cases n : x = ⊥
  · rw [n,h.extend_zero]; exact bot_le
  have m : y ≠ ⊥ := fun t => n (le_bot_iff.mp (l.trans t.le))
  by_cases a : IsAtom x
  · by_cases b : IsAtom y
    · rw [(b.le_iff_eq n).mp l]
    exact (h.at_atom i a ⟨m,b⟩).mpr l
  have p : Wide x := ⟨n,a⟩
  rw [h.extend_wide i p,h.extend_wide i (p.up l)]
  exact i.monotone (show (⟨x,p⟩ : Regions B) ≤ ⟨y,p.up l⟩ from l)

theorem extend_back (g : Ample C) (x : B) : g.extend i.symm (h.extend i x) = x := by
  by_cases n : x = ⊥
  · rw [n,h.extend_zero,g.extend_zero]
  by_cases a : IsAtom x
  · rw [g.extend_atom i.symm (h.carries_atom i a)]
    have t : (⟨(h.extend i x)ᶜ,g.other (h.carries_atom i a)⟩ : Regions C) =
        i ⟨xᶜ,h.other a⟩ := Subtype.ext (by
      change (h.extend i x)ᶜ = _
      rw [h.extend_atom i a,compl_compl])
    rw [t,i.symm_apply_apply]
    exact compl_compl _
  have p : Wide x := ⟨n,a⟩
  rw [h.extend_wide i p,g.extend_wide i.symm (i ⟨x,p⟩).property]
  exact congrArg Subtype.val (i.symm_apply_apply ⟨x,p⟩)

def lift : B ≃o C :=
  let g := h.transfer i
  let e : B ≃ C := ⟨h.extend i,g.extend i.symm,h.extend_back i g,g.extend_back i.symm h⟩
  e.toOrderIso (h.extend_mono i) (g.extend_mono i.symm)

theorem lift_wide (p : Wide x) : h.lift i x = (i ⟨x,p⟩).val := h.extend_wide i p

end Ample

#print axioms Ample.extend_atom
#print axioms Ample.at_atom
#print axioms Ample.extend_mono
#print axioms Ample.extend_back
#print axioms Ample.lift
#print axioms Ample.lift_wide

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
