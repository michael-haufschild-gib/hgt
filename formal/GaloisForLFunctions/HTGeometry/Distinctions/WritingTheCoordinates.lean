import GaloisForLFunctions.HTGeometry.Distinctions.DisjointCoordinates

/-!
# Independent choice inside every component

In the completion the intersection with each part can be
specified arbitrarily. Returning to the original statements
requires exactly one of two bounds on the number of entries.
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

def Supported (κ : Cardinal.{v}) (p q : I → B) :=
  #{i // q i ≠ ⊥} < κ ∨ #{i // q i ≠ p i} < κ

def Gives (p q : I → B) (x : B) := ∀ i, x ⊓ p i = q i

theorem coordinate_test {P : DedekindCut B} (k : Decomposes κ p) (b : Helly B)
    (m : FirstGap B κ) (l : ∀ i, P ⊓ principal (p i) = principal (q i)) :
    Realized P ↔ Supported κ p q := by
  have t : hits (fun i => principal (p i)) P = {i | q i ≠ ⊥} := by
    ext i
    change (¬ Disjoint (principal (p i)) P) ↔ q i ≠ ⊥
    rw [disjoint_iff,inf_comm,l,Profiles.Cuts.zero_iff]
  have u : hits (fun i => principal (p i)) Pᶜ = {i | q i ≠ p i} := by
    ext i
    change (¬ Disjoint (principal (p i)) Pᶜ) ↔ q i ≠ p i
    rw [disjoint_compl_right_iff,← inf_eq_right,l,principal_equal]
  rw [k.test b m,t,u]
  rfl

theorem coordinate_meet {p q : I → C}
    (d : Pairwise fun i j => Disjoint (p i) (p j)) (t : ∀ i, q i ≤ p i) (i : I) :
    (⨆ j, q j) ⊓ p i = q i := by
  refine le_antisymm ?_ (le_inf (le_iSup q i) (t _))
  rw [iSup_inf_eq]
  apply iSup_le
  intro j
  rcases eq_or_ne j i with rfl|n
  · exact inf_le_left
  rw [(Disjoint.mono (t _) le_rfl (d n)).eq_bot]
  exact bot_le

theorem Decomposes.read (h : Decomposes κ p) :
    x ≤ y ↔ ∀ i, x ⊓ p i ≤ y ⊓ p i := by
  refine ⟨fun k _ => inf_le_inf_right _ k,fun k => ?_⟩
  rw [← principal_le_principal,← by_components h.2.2 (principal x)]
  refine iSup_le fun i => ?_
  rw [← prime_inf,principal_le_principal]
  exact (k i).trans inf_le_left

theorem Decomposes.write (h : Decomposes κ p) (b : Helly B) (g : FirstGap B κ)
    (l : ∀ i, q i ≤ p i) :
    (∃! x, Gives p q x) ↔ Supported κ p q := by
  constructor
  · rintro ⟨x,t,_⟩
    exact (coordinate_test (P := principal x) h b g
      (fun i => by rw [← prime_inf,t i])).mp ⟨x,rfl⟩
  intro r
  have t (i) : (⨆ j, principal (q j)) ⊓ principal (p i) = principal (q i) :=
    coordinate_meet h.1.old.2 (fun j => principal_le_principal.mpr (l j)) i
  obtain ⟨x,e⟩ := (coordinate_test h b g t).mpr r
  have u : Gives p q x := by
    intro i
    rw [← principal_equal,prime_inf,← e,t]
  refine ⟨x,u,fun y m => le_antisymm (h.read.mpr fun i => ?_) (h.read.mpr fun i => ?_)⟩
  · rw [m i,u i]
  rw [m i,u i]

#print axioms coordinate_test
#print axioms coordinate_meet
#print axioms Decomposes.read
#print axioms Decomposes.write

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
