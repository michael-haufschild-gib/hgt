import GaloisForLFunctions.HTGeometry.Distinctions.UncertaintySupport

/-!
# Regions visible to compatibility

Call a region two-sided when both it and its complement
can be split. A sufficiently large algebra has a strict
comparison between such regions. This test avoids any
choice of points.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Profiles

def TwoSided (x : B) := Wide x ∧ Wide xᶜ

abbrev Core (B : Type*) [BooleanAlgebra B] := {x : B // TwoSided x}

def flip (p : Core B) : Core B :=
  ⟨p.valᶜ,p.property.2,by rw [compl_compl]; exact p.property.1⟩

theorem flip_flip (p : Core B) : flip (flip p) = p := Subtype.ext (compl_compl _)

theorem core_disjoint (p q : Core B) : Disjoint p.val q.val ↔ p ≤ flip q :=
  le_compl_iff_disjoint_right.symm

def Rich (B : Type*) [BooleanAlgebra B] := ∃ p q : Core B, p < q

theorem Rich.ample (h : Rich B) : Ample B := by
  obtain ⟨p,q,t⟩ := h
  exact ⟨p.val,p.property.1,fun e => t.not_ge (show q.val ≤ p.val from le_top.trans e.ge)⟩

theorem Rich.transfer (h : Rich B) (e : Core B ≃o Core C) : Rich C := by
  obtain ⟨p,q,t⟩ := h
  exact ⟨_,_,e.lt_iff_lt.mpr t⟩

def Dual (e : Core B ≃o Core C) := ∀ p, e (flip p) = flip (e p)

variable {e : Core B ≃o Core C}

theorem Dual.symm (h : Dual e) : Dual e.symm := by
  intro x
  apply e.injective
  rw [e.apply_symm_apply,h,e.apply_symm_apply]

theorem dual_iff : Dual e ↔ ∀ p q, Disjoint (e p).val (e q).val ↔ Disjoint p.val q.val := by
  constructor
  · intro h p q
    rw [core_disjoint,core_disjoint,← h,e.le_iff_le]
  intro h p
  apply le_antisymm
  · exact (core_disjoint _ _).mp ((h _ _).mpr ((core_disjoint _ _).mpr le_rfl))
  obtain ⟨q,t⟩ := e.surjective (flip (e p))
  rw [← t,e.le_iff_le]
  exact (core_disjoint _ _).mp ((h q p).mp ((core_disjoint _ _).mpr t.le))

#print axioms flip_flip
#print axioms Rich.ample
#print axioms Rich.transfer
#print axioms Dual.symm
#print axioms dual_iff

end Profiles

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
