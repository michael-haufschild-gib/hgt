import Mathlib.RepresentationTheory.FiniteIndex
import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Tate.TateRestrictionCorestriction
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteCohomologyRestrictionIndex

/-! Corestriction after restriction multiplies Tate classes by the subgroup index. -/

namespace GroundTheory.GroupCoh

open CategoryTheory Limits Rep

universe u

variable {k G : Type u} [CommRing k] [Group G]

section Additive

variable [Fintype G]

instance tateCohomologyFunctor_additive (n : ℤ) :
    (tateCohomologyFunctor (R := k) (G := G) n).Additive := by
  unfold tateCohomologyFunctor
  infer_instance

end Additive

section Tate

variable [Fintype G] (S : Subgroup G) [Fintype S]

open scoped Classical in

theorem tateIndIso_inv_eq (B : Rep.{u} k S) (n : ℤ) :
    (tateIndIso S B n).inv =
      (tateCoindIso S B n).inv ≫ (tateCohomologyFunctor n).map (indCoindIso.{u, u, u} B).inv :=
  rfl

theorem tateRes_app_comp_tateCores_app (A : Rep.{u} k G) (n : ℤ) :
    (tateRes S n).app A ≫ (tateCores S n).app A = S.index • 𝟙 (tateCohomology A n) := by
  classical
  let B := Rep.res S.subtype A
  let F := tateCohomologyFunctor (R := k) (G := G) n
  let u : A ⟶ Rep.coind S.subtype B := (resCoindAdjunction k S.subtype).unit.app A
  let c : Rep.ind S.subtype B ⟶ A := (indResAdjunction k S.subtype).counit.app A
  let e := tateCoindIso S B n
  let f : Rep.coind S.subtype B ⟶ Rep.ind S.subtype B := (indCoindIso B).inv
  rw [tateRes_app, tateCores_app, tateIndIso_inv_eq]
  change (F.map u ≫ e.hom) ≫ e.inv ≫ F.map f ≫ F.map c = _
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, ← Functor.map_comp]
  have h : u ≫ f ≫ c = S.index • 𝟙 A := unit_comp_indCoindIso_inv_comp_counit S A
  rw [h, Functor.map_nsmul]
  exact congrArg (S.index • ·) (F.map_id A)

end Tate

end GroundTheory.GroupCoh
