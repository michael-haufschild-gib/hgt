import GaloisForLFunctions.HTGeometry.Distinctions.AtomicFamilyRecovery
import GaloisForLFunctions.HTGeometry.Distinctions.RepresentableSupports

/-!
# Exact range of the common uncertainty of a recovering family

A completed region can remain in the support of every member
of a recovering family exactly when it contains no atom.
Even when that region is unrepresentable, a family of languages
retaining one prescribed statement at a time attains it.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Profiles

namespace Cuts

open DedekindCut

variable {P Q R : DedekindCut B}

variable {S T : Set (Loss B)}

theorem retain_support (h : Diffuse P) (l : P ≤ principal r) (x : B) :
    P ≤ extent ((forget r).retain x) := by
  have a : forget (r ⊓ x) ≤ (forget r).retain x :=
    retain_greatest.mpr ⟨forget_mono inf_le_left,forget_keeps.mpr (.inl inf_le_right)⟩
  have b : forget (r ⊓ xᶜ) ≤ (forget r).retain x :=
    retain_greatest.mpr ⟨forget_mono inf_le_left,forget_keeps.mpr (.inr inf_le_right)⟩
  have t := (diffuse_cut h _).trans (extent_mono a)
  have s := (diffuse_cut h _).trans (extent_mono b)
  rw [prime_inf,← inf_assoc,inf_eq_left.mpr l] at t
  rw [prime_inf,← inf_assoc,inf_eq_left.mpr l,principal_not] at s
  exact (split_at P (principal x)).ge.trans (sup_le t s)

def coveringLosses (P : DedekindCut B) := {u : Loss B | P ≤ extent u}

theorem achieves (h : Diffuse P) : Recovers (coveringLosses P) := by
  intro x n
  have t : P ≤ principal ⊤ := by rw [prime_top]; exact le_top
  exact ⟨_,retain_support h t x,x,n,le_rfl,retain_keeps _ _⟩

theorem achieved_region (h : Diffuse P) : common (coveringLosses P) = P := by
  refine le_antisymm (from_above.mpr fun x l => ?_) (below_common.mpr fun _ k => k)
  have t := retain_support h l x
  exact (common_le (S := coveringLosses P) (u := (forget x).retain x) t).trans
    (extent_below.mpr (retain_le _ _))

theorem possible_common :
    (∃ S : Set (Loss B), Recovers S ∧ common S = P) ↔ Diffuse P := by
  refine ⟨?_,fun h => ⟨_,achieves h,achieved_region h⟩⟩
  rintro ⟨S,k,rfl⟩
  exact no_common_atom k

theorem every_family :
    (∀ S : Set (Loss B), Recovers S ↔ common S = ⊥) ↔ IsAtomic B := by
  refine ⟨fun t => (isAtomic_iff _).mpr fun r => ?_,fun _ _ => recovery_on_atoms⟩
  by_cases n : ∃ x, IsAtom x ∧ x ≤ r
  · exact .inr n
  have k : Diffuse (principal r) := fun x a l => n ⟨x,a,principal_le_principal.mp l⟩
  exact .inl (zero_iff.mp ((achieved_region k).symm.trans ((t _).mp (achieves k))))

theorem finite_subfamilies_fail (k : Diffuse P) (n : P ≠ ⊥) :
    Recovers (coveringLosses P) ∧
      ∀ S ⊆ coveringLosses P, S.Finite → ¬Recovers S := by
  refine ⟨achieves k,fun S h a b => n ?_⟩
  exact bot_unique (((below_common (S := S) (P := P)).mpr fun _ t => h t).trans
    ((finite_recovery a).mp b).le)

#print axioms retain_support
#print axioms achieves
#print axioms achieved_region
#print axioms possible_common
#print axioms every_family
#print axioms finite_subfamilies_fail

end Cuts

end Profiles

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
