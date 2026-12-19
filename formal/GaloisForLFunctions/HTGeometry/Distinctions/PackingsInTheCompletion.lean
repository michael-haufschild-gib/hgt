import GaloisForLFunctions.HTGeometry.Distinctions.OneSmallSide

/-!
# Counting packings in the completion

Completing the algebra does not change the size of the
largest disjoint families inside an original statement.
Every completed statement is a disjoint union of original
ones, which can be chosen under any prescribed dense cover.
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

theorem Packing.old (h : Packing p x) :
    Packing (fun i => principal (p i)) (principal x) :=
  ⟨fun i => ⟨mt Profiles.Cuts.zero_iff.mp (h.1 i).1,principal_le_principal.mpr (h.1 i).2⟩,
    fun _ _ n => old_disjoint.mpr (h.2 n)⟩

theorem principal_size :
    SmallSide κ (principal x) ↔ SmallSide κ x := by
  refine ⟨fun h _ _ k => h _ _ k.old,fun t J f l => ?_⟩
  choose q b c using fun i => contains (l.1 i).1
  exact t J q ⟨fun i => ⟨b i,principal_le_principal.mp ((c i).trans (l.1 i).2)⟩,
    fun _ _ n => old_disjoint.mp (Disjoint.mono (c _) (c _) (l.2 n))⟩

theorem packing_cover (l : ∀ x ∈ U, principal x ≤ P ∧ x ≠ ⊥)
    (h : ∀ Q, Q ≤ P → Q ≠ ⊥ → ∃ x ∈ U, principal x ≤ Q) :
    ∃ V ⊆ U, Packing (fun i : V => principal i.val) P ∧
      (⨆ i : V, principal i.val) = P := by
  obtain ⟨V,t,m,r⟩ := maximal_packing U
  have b : Packing (fun i : V => principal i.val) P :=
    ⟨fun i => ⟨mt Profiles.Cuts.zero_iff.mp (l _ (t i.property)).2,(l _ (t i.property)).1⟩,
      fun i j n => old_disjoint.mpr (m i.property j.property fun v => n (Subtype.ext v))⟩
  refine ⟨V,t,b,le_antisymm (iSup_le fun i => (b.1 i).2) (without.mpr ?_)⟩
  by_contra k
  obtain ⟨x,w,e⟩ := h _ inf_le_left k
  apply (l _ w).2 (r _ w ?_)
  intro y g
  have a := le_iSup (fun i : V => principal i.val) (⟨y,g⟩ : V)
  exact old_disjoint.mp (Disjoint.mono (e.trans inf_le_right) a disjoint_compl_left)

theorem cover (P : DedekindCut B) :
    ∃ V : Set B, Packing (fun i : V => principal i.val) P ∧
      (⨆ i : V, principal i.val) = P := by
  let U := {x : B | principal x ≤ P ∧ x ≠ ⊥}
  have h (Q) (l : Q ≤ P) (n : Q ≠ ⊥) : ∃ x ∈ U, principal x ≤ Q := by
    obtain ⟨x,t,b⟩ := contains n
    exact ⟨x,⟨b.trans l,t⟩,b⟩
  obtain ⟨V,_,t⟩ := packing_cover (fun _ k => k) h
  exact ⟨V,t⟩

theorem SmallJoins.contains (h : SmallJoins B κ) (k : SmallSide κ P) : Realized P := by
  obtain ⟨V,t,e⟩ := cover P
  rw [← e]
  exact represented_join.mpr (h V (k _ _ t))

#print axioms Packing.old
#print axioms principal_size
#print axioms packing_cover
#print axioms cover
#print axioms SmallJoins.contains

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
