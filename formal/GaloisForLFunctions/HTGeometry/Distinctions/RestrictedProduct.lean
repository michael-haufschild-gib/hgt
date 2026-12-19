import GaloisForLFunctions.HTGeometry.Distinctions.WritingTheCoordinates

/-!
# Restricted products of complete intervals

The algebra is the full set of tuples that are zero in
all but a small set of positions or full in all but a small
set of positions. Each interval is complete.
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

abbrev Tuples (κ : Cardinal.{v}) (p : I → B) :=
  {q : I → B // (∀ i, q i ≤ p i) ∧ Supported κ p q}

theorem Decomposes.coordinates (h : Decomposes κ p) (b : Helly B) (g : FirstGap B κ) (x : B) :
    Supported κ p (fun i => x ⊓ p i) :=
  (h.write b g (fun _ => inf_le_right)).mp ⟨x,fun _ => rfl,fun _ t =>
    le_antisymm (h.read.mpr fun i => (t i).le) (h.read.mpr fun i => (t i).ge)⟩

def Decomposes.present (h : Decomposes κ p) (b : Helly B) (g : FirstGap B κ) :
    B ≃o Tuples κ p where
  toEquiv := Equiv.ofBijective (fun x =>
    (⟨fun i => x ⊓ p i,fun _ => inf_le_right,h.coordinates b g x⟩ : Tuples κ p)) (by
      constructor
      · intro x y e
        have l : ∀ i, x ⊓ p i = y ⊓ p i := congrFun (congrArg Subtype.val e)
        exact le_antisymm (h.read.mpr fun i => (l i).le) (h.read.mpr fun i => (l i).ge)
      intro q
      obtain ⟨x,t,-⟩ := (h.write b g q.property.1).mpr q.property.2
      exact ⟨x,Subtype.ext (funext t)⟩)
  map_rel_iff' := h.read.symm

theorem restricted_product (b : Helly B) (g : FirstGap B κ) :
    ∃ (I : Type v) (p : I → B), κ ≤ #I ∧ (∀ i, CompleteInside (p i)) ∧
      ∃ e : B ≃o Tuples κ p, ∀ x i, (e x).val i = x ⊓ p i := by
  obtain ⟨I,p,t⟩ := b.parts g
  refine ⟨I,p,?_,fun i => (t.2.1 i).complete g.1,t.present b g,fun _ _ => rfl⟩
  by_contra! n
  have h : SmallSide κ (⊤ : DedekindCut B) :=
    (t.count g.regular _).mpr ((mk_set_le _).trans_lt n)
  rw [← prime_top,principal_size] at h
  exact first_gap.mpr ⟨κ,g⟩ (h.complete g.1)

#print axioms Decomposes.coordinates
#print axioms Decomposes.present
#print axioms restricted_product

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
