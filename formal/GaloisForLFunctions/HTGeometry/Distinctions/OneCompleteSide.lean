import GaloisForLFunctions.HTGeometry.Distinctions.PackingsInTheCompletion

/-!
# Which completed statements are original?

The first missing cardinal and the completed algebra
determine all the original statements. One side of each
original cut is complete. The other is incomplete.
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

def Admitted (κ : Cardinal.{v}) (x : B) := SmallSide κ x ∨ SmallSide κ xᶜ

theorem realized_by_size (g : FirstGap B κ) :
    Helly B ↔ ∀ P : DedekindCut B, Realized P ↔ Admitted κ P := by
  rw [size_test g]
  have e (x : B) : Admitted κ (principal x) ↔ Admitted κ x := by
    rw [Admitted,principal_size,← principal_not,principal_size]
    rfl
  constructor
  · intro t P
    constructor
    · rintro ⟨x,rfl⟩
      exact (e x).mpr (t x)
    rintro (k|k)
    · exact g.1.contains k
    have r := (g.1.contains k).neg
    rwa [compl_compl] at r
  intro t x
  exact (e x).mp ((t _).mp ⟨x,rfl⟩)

theorem SmallSide.complete (h : SmallSide κ x) (k : SmallJoins B κ) :
    CompleteInside x := by
  intro U m
  have b : (⨆ i : U, principal i.val) ≤ principal x :=
    iSup_le fun i => principal_le_principal.mpr (m i.property)
  exact represented_join.mp (k.contains ((principal_size.mpr h).down b))

theorem inside_iff_all :
    CompleteInside x ↔ ∀ P ≤ principal x, Realized P := by
  constructor
  · intro h P l
    obtain ⟨U,t,e⟩ := cover P
    rw [← e]
    exact represented_join.mpr (h U fun i m =>
      principal_le_principal.mp ((t.1 (⟨i,m⟩ : U)).2.trans l))
  exact fun h U m => represented_join.mp (h _ (iSup_le fun i =>
    principal_le_principal.mpr (m i.property)))

theorem complete_both (p : CompleteInside x) (q : CompleteInside xᶜ) :
    CompleteInside (⊤ : B) := by
  apply all_represented.mp
  intro P
  have b : Realized (P ⊓ principal x) := (inside_iff_all.mp p) _ inf_le_right
  have t : Realized (P ⊓ principal xᶜ) := (inside_iff_all.mp q) _ inf_le_right
  rw [principal_not] at t
  have l := original_sup b t
  rwa [sup_inf_inf_compl] at l

theorem complete_side (k : Helly B) (g : FirstGap B κ) :
    CompleteInside x ↔ SmallSide κ x := by
  refine ⟨fun h => ?_,fun m => m.complete g.1⟩
  exact ((size_test g).mp k x).resolve_right fun t =>
    (first_gap.mpr ⟨κ,g⟩) (complete_both h (t.complete g.1))

theorem unique_complete_side (k : Helly B) (g : FirstGap B κ) (x : B) :
    CompleteInside x ↔ ¬ CompleteInside xᶜ :=
  ⟨fun b t => first_gap.mpr ⟨κ,g⟩ (complete_both b t),fun b =>
    (complete_side k g).mpr (((size_test g).mp k x).resolve_right
      fun r => b ((complete_side k g).mpr r))⟩

#print axioms realized_by_size
#print axioms SmallSide.complete
#print axioms inside_iff_all
#print axioms complete_both
#print axioms complete_side
#print axioms unique_complete_side

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
