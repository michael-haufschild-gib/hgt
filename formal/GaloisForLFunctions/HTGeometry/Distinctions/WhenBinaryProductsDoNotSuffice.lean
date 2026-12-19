import GaloisForLFunctions.HTGeometry.Distinctions.RegularAtomicTables

/-!
# Gluing all partial exchanges need not allow all products

A singular threshold gives the exact separation. The
least singular cardinal already supplies a counterexample.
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

open Elementary Atoms

variable {D E : Set (Point B)}

open Sizes

theorem model_products (X : Type v) (b : ℵ₀ ≤ κ) :
    Products (model X b) ↔ #X < κ ∨ κ.IsRegular := by
  letI := atomic X b
  rw [regular_test b (model_threshold X b),← mk_congr (labels X b)]

theorem singular_example (l : κ.IsSingular) :
    Joins (model κ.out l.aleph0_le) ∧ ¬ Products (model κ.out l.aleph0_le) := by
  refine ⟨joins _ _,?_⟩
  rw [model_products,mk_out]
  exact not_or.mpr ⟨lt_irrefl _,l.not_isRegular⟩

theorem binary_separation :
    ∃ (B : Type v) (_ : BooleanAlgebra B),
      IsAtomic B ∧ Joins B ∧ ¬ Products B := by
  exact ⟨_,_,atomic _ _,singular_example isSingular_aleph_omega0⟩

theorem failed_upgrade [IsAtomic B] :
    Joins B ∧ ¬Products B ↔
      ∃ κ, κ.IsSingular ∧ Threshold B κ ∧ κ ≤ #(Point B) := by
  constructor
  · rintro ⟨k,n⟩
    obtain ⟨κ,b,t⟩ := infinite_threshold.mp k
    rw [regular_test b t] at n
    obtain ⟨s,l⟩ := not_or.mp n
    exact ⟨κ,⟨b,fun e => l ⟨b,e.ge⟩⟩,t,not_lt.mp s⟩
  rintro ⟨κ,l,h,m⟩
  rw [regular_test l.aleph0_le h]
  exact ⟨infinite_threshold.mpr ⟨_,l.aleph0_le,h⟩,
    not_or.mpr ⟨m.not_gt,l.not_isRegular⟩⟩

#print axioms model_products
#print axioms singular_example
#print axioms binary_separation
#print axioms failed_upgrade

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
