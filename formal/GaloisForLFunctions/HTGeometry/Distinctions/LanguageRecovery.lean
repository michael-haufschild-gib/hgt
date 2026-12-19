import GaloisForLFunctions.HTGeometry.Distinctions.DetectionFromStatements
import Mathlib.Data.Set.Lattice

/-!
# Reconstruction from arbitrary families of languages

One asks whether every nonzero statement has a nonzero
refinement expressible in some retained language. Recovery
determines every statement by its retained lower bounds and
also by its retained upper bounds. Two members suffice exactly
when adaptive and uniform witnesses coincide.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {S T : Set (Loss B)}

def Recovers (S : Set (Loss B)) :=
  ∀ x : B, x ≠ ⊥ → ∃ u ∈ S, ∃ y : B, y ≠ ⊥ ∧ y ≤ x ∧ u.Keeps y

theorem recovery_iff : Recovers S ↔ ∀ x : B, (∀ u ∈ S, u.must x = ⊥) → x = ⊥ := by
  constructor
  · intro h x k
    by_contra a
    obtain ⟨u,t,y,n,l,b⟩ := h x a
    exact n (le_bot_iff.mp ((b.ge.mpr l).trans (k u t).le))
  intro h x k
  by_contra a
  exact k (h x fun u t => by_contra fun n => a ⟨u,t,_,n,u.below x,u.keeps_must x⟩)

theorem Recovers.mono (h : Recovers S) (s : S ⊆ T) : Recovers T :=
  fun x n => by
    obtain ⟨u,t,k⟩ := h x n
    exact ⟨u,s t,k⟩

theorem Recovers.compare (h : Recovers S) : x ≤ y ↔ ∀ u ∈ S, u.must x ≤ y := by
  refine ⟨fun k u _ => (u.below _).trans k,fun k => Loss.without.mpr ?_⟩
  by_contra a
  obtain ⟨u,t,z,n,l,b⟩ := h _ a
  have r := (b.ge.mpr (l.trans inf_le_left)).trans (k u t)
  exact n (le_bot_iff.mp ((le_inf r (l.trans inf_le_right)).trans inf_compl_eq_bot.le))

theorem Recovers.consequences (h : Recovers S) : x ≤ y ↔ ∀ u ∈ S, x ≤ u.may y := by
  have k := h.compare (x := yᶜ) (y := xᶜ)
  simpa only [Loss.must_compl,compl_le_compl_iff_le] using k

theorem recovery_order : Recovers S ↔
    ∀ x y : B, x ≤ y ↔ ∀ u ∈ S, u.must x ≤ y := by
  refine ⟨fun h _ _ => h.compare,recovery_iff.mpr ∘ ?_⟩
  exact fun k x t => le_bot_iff.mp ((k _ _).mpr fun u a => (t u a).le)

theorem one_recovers : Recovers {u} ↔ u = ⊥ := by
  constructor
  · intro h
    exact Loss.exact_iff.mpr fun x => Loss.fixed_lower.mpr
      (le_antisymm (u.below x) (h.compare.mpr (by rintro _ rfl; exact le_rfl)))
  rintro rfl x n
  exact ⟨_,rfl,x,n,le_rfl,rfl⟩

theorem separates : Recovers {u,v} ↔ u.Detects v := by
  rw [recovery_iff]
  exact ⟨fun k x a b => k x (by rintro _ (rfl|rfl); exact a; exact b),
    fun k x a => k x (a u (.inl rfl)) (a v (.inr rfl))⟩

theorem recovery : Recovers {u,v} ↔ u.Apart v :=
  separates.trans ⟨Loss.Detects.apart,fun h => Loss.Uniform.detects (fun x => (h.mixed x).le)⟩

theorem witness_criterion : u.Uniform v ↔ Recovers {u,v} :=
  ⟨fun h => separates.mpr h.detects,fun h x => ((recovery.mp h).mixed x).le⟩

theorem mixed_criterion : u.Mixed v ↔ Recovers {u,v} :=
  ⟨fun h => witness_criterion.mp (fun x => (h x).le),fun h => (recovery.mp h).mixed⟩

theorem reconstruct_below : Recovers {u,v} ↔ ∀ x, u.must x ⊔ v.must x = x := by
  rw [separates]
  refine ⟨Loss.Detects.recover,fun h x a b => ?_⟩
  simpa only [a,b,sup_bot_eq] using (h x).symm

theorem reconstruct_above : Recovers {u,v} ↔ ∀ x, u.may x ⊓ v.may x = x := by
  refine ⟨fun h => (separates.mp h).recover_upper,fun h => reconstruct_below.mpr fun x => ?_⟩
  simpa only [Loss.may_compl,compl_inf,compl_compl] using congrArg compl (h xᶜ)

#print axioms recovery_iff
#print axioms Recovers.compare
#print axioms Recovers.consequences
#print axioms recovery_order
#print axioms one_recovers
#print axioms recovery
#print axioms witness_criterion
#print axioms mixed_criterion
#print axioms reconstruct_below
#print axioms reconstruct_above

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
