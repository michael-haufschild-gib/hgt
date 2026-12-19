import GaloisForLFunctions.HTGeometry.Distinctions.CanonicalCuts

/-!
# All regular thresholds give simultaneous products

Unions of fewer than the threshold many admitted regions
are admitted. A large summand forces a small complement.
If all summands are small, regularity bounds the union.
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

theorem admitted_sum (k : κ.IsRegular) (m : #I < κ) {f : I → C}
    (h : ∀ i, Admitted κ (f i)) : Admitted κ (⨆ i, f i) := by
  by_cases y : ∀ i, SmallSide κ (f i)
  · exact .inl (small_sum k m y)
  obtain ⟨i,l⟩ := not_forall.mp y
  exact .inr (((h _).resolve_left l).down (compl_le_compl (le_iSup f i)))

theorem small_joins_cuts (C : Type v) [CompleteBooleanAlgebra C] (k : κ.IsRegular) :
    SmallJoins (cuts C k.aleph0_le) κ := by
  intro S m
  let f (i : S) := i.val.val
  have a : Admitted κ (⨆ i, f i) := admitted_sum k m (fun i => i.val.property)
  refine ⟨⟨_,a⟩,?_,?_⟩
  · intro x p
    exact le_iSup f ⟨x,p⟩
  intro x l
  exact iSup_le fun i => (show f i ≤ x.val from l i.property)

theorem arbitrary_model (C : Type v) [CompleteBooleanAlgebra C] (k : κ.IsRegular) :
    Helly (cuts C k.aleph0_le) :=
  ((one_side_cuts C k.aleph0_le).crossing (small_joins_cuts C k)).solutions.helly

#print axioms admitted_sum
#print axioms small_joins_cuts
#print axioms arbitrary_model

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
