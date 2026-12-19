import GaloisForLFunctions.HTGeometry.Distinctions.AllCutModels

/-!
# Recognizing a statement by its nonzero components

Fix a partition of the completion into small original parts.
A completed statement is small exactly when it meets fewer
than the threshold many parts.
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

variable {C : Type v} [CompleteBooleanAlgebra C] {t : ℵ₀ ≤ κ}

def Decomposes (κ : Cardinal.{v}) (p : I → B) :=
  Packing p ⊤ ∧ (∀ i, SmallSide κ (p i)) ∧ (⨆ i, principal (p i)) = ⊤

theorem Helly.parts (h : Helly B) (g : FirstGap B κ) :
    ∃ (I : Type v) (p : I → B), Decomposes κ p := by
  obtain ⟨U,a,b,c⟩ := ((size_test g).mp h).partition g.infinite
  exact ⟨U,Subtype.val,
    ⟨fun i => ⟨mt Profiles.Cuts.zero_iff.mpr (a.1 i).1,le_top⟩,
      fun _ _ n => old_disjoint.mp (a.2 n)⟩,fun i => principal_size.mp (b i),c⟩

theorem by_components {p : I → C} (w : (⨆ i, p i) = ⊤) (x : C) :
    (⨆ i, x ⊓ p i) = x := by
  rw [← inf_iSup_eq,w,inf_top_eq]

theorem small_by_hits {p : I → C} (k : κ.IsRegular)
    (m : Pairwise fun i j => Disjoint (p i) (p j))
    (l : ∀ i, SmallSide κ (p i)) (w : (⨆ i, p i) = ⊤) (x : C) :
    SmallSide κ x ↔ #(hits p x) < κ := by
  refine ⟨fun h => h.hits_lt m,fun h => ?_⟩
  have t : SmallSide κ (⨆ i : hits p x, p i.val) :=
    small_sum k h (fun i => l i.val)
  apply t.down
  refine (by_components w x).ge.trans ?_
  apply iSup_le
  intro i
  by_cases d : Disjoint (p i) x
  · rw [d.symm.eq_bot]; exact bot_le
  exact inf_le_right.trans (le_iSup (fun i : hits p x => p i.val) ⟨i,d⟩)

theorem Decomposes.count (h : Decomposes κ p) (k : κ.IsRegular) (P : DedekindCut B) :
    SmallSide κ P ↔ #(hits (fun i => principal (p i)) P) < κ :=
  small_by_hits k h.1.old.2 (fun i => principal_size.mpr (h.2.1 i)) h.2.2 P

theorem Decomposes.test (h : Decomposes κ p) (k : Helly B) (g : FirstGap B κ) :
    Realized P ↔ #(hits (fun i => principal (p i)) P) < κ ∨
      #(hits (fun i => principal (p i)) Pᶜ) < κ := by
  rw [(realized_by_size g).mp k,Admitted,h.count g.regular,h.count g.regular]

#print axioms Helly.parts
#print axioms by_components
#print axioms small_by_hits
#print axioms Decomposes.count
#print axioms Decomposes.test

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
