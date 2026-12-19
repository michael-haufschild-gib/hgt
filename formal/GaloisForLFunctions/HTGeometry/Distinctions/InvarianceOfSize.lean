import GaloisForLFunctions.HTGeometry.Distinctions.TransportingCuts

/-!
# Invariance of both size tests

The least cardinal of a failed union and the possible
sizes of disjoint families are preserved by order alone.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers Answers.Simultaneous DedekindCut Profiles.Cuts

universe v

variable {B : Type v} [BooleanAlgebra B] {u v w : Loss B} {x y r s : B}
  {P Q R : DedekindCut B} {a b c : Loss (DedekindCut B)}

variable {I : Type v} {p q : I → B} {d : B} {U V : Set B}

variable {J : Type*} {f : J → Loss B} {g : J → DedekindCut B}

open Readings.Incidence.Unions

open Cardinal

variable {κ μ : Cardinal.{v}}

variable {C : Type v} [BooleanAlgebra C] {e : B ≃o C}
  {i : DedekindCut B ≃o DedekindCut C}

theorem FirstGap.bound (g : FirstGap B κ) (m : SmallJoins C μ) (e : B ≃o C) : μ ≤ κ := by
  obtain ⟨U,rfl,n⟩ := g.2
  by_contra! r
  obtain ⟨y,h,l⟩ := m _ ((mk_image_eq (s := U) e.injective).trans_lt r)
  refine n ⟨e.symm y,fun x t => e.le_symm_apply.mpr (h ⟨x,t,rfl⟩),fun z h =>
    e.symm_apply_le.mpr (l ?_)⟩
  rintro _ ⟨x,t,rfl⟩
  exact e.monotone (h t)

theorem FirstGap.invariant (g : FirstGap B κ) (m : FirstGap C μ) (e : B ≃o C) :
    κ = μ :=
  le_antisymm (m.bound g.1 e.symm) (g.bound m.1 e)

theorem Packing.transform (k : Packing p x) (e : B ≃o C) :
    Packing (e ∘ p) (e x) := by
  refine ⟨fun j => ⟨fun l => (k.1 j).1 (e.injective (l.trans e.map_bot.symm)),
    e.monotone (k.1 j).2⟩,fun j l n => ?_⟩
  change Disjoint (e (p j)) (e (p l))
  rw [disjoint_iff,← e.map_inf,(k.2 n).eq_bot,e.map_bot]

theorem size_invariant (e : B ≃o C) : SmallSide κ (e x) ↔ SmallSide κ x := by
  refine ⟨fun h _ _ t => h _ _ (t.transform e),fun h _ _ t => ?_⟩
  have s := t.transform e.symm
  rw [e.symm_apply_apply] at s
  exact h _ _ s

theorem admitted_invariant (e : B ≃o C) : Admitted κ (e x) ↔ Admitted κ x := by
  rw [Admitted,Admitted,size_invariant,← map_not,size_invariant]

#print axioms FirstGap.bound
#print axioms FirstGap.invariant
#print axioms Packing.transform
#print axioms size_invariant
#print axioms admitted_invariant

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
