import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.PointedEtaleAlgebras
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! Every element of the pointed étale colimit with nonzero
specialization becomes a unit in an étale localization. -/

noncomputable section

open CategoryTheory Limits

namespace GlobalTheory.EtC.PointedEtaleAlgebra

attribute [local instance] IsFiltered.isConnected

variable (A k : Type) [CommRing A] [Field k] [Algebra A k]

abbrev colimObject : Under (CommRingCat.of A) := colimit (diagram A k)

abbrev Colim := (colimObject A k).right

instance : Algebra A (Colim A k) := (colimObject A k).hom.hom.toAlgebra

def inclusion (X : PointedEtaleAlgebra A k) : X.Ring →ₐ[A] Colim A k where
  toRingHom := (colimit.ι (diagram A k) X).right.hom
  commutes' a := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Under.w (colimit.ι (diagram A k) X))) a

private def pointCocone : Cocone (diagram A k) where
  pt := Under.mk (CommRingCat.ofHom (algebraMap A k))
  ι :=
    { app := fun X => Under.homMk (CommRingCat.ofHom X.point.toRingHom) (by
        ext a
        exact X.point.commutes a)
      naturality := fun X Y f => by
        ext b
        exact map_point f b }

def specialize : Colim A k →ₐ[A] k where
  toRingHom := (colimit.desc (diagram A k) (pointCocone A k)).right.hom
  commutes' a := DFunLike.congr_fun
    (congrArg CommRingCat.Hom.hom (Under.w (colimit.desc (diagram A k) (pointCocone A k)))) a

variable {A k}

@[simp] theorem specialize_inclusion (X : PointedEtaleAlgebra A k) (b : X.Ring) :
    specialize A k (inclusion A k X b) = X.point b :=
  congrArg (fun f => f.right.hom b) (colimit.ι_desc (pointCocone A k) X)

@[simp] theorem inclusion_map {X Y : PointedEtaleAlgebra A k} (f : X ⟶ Y) (b : X.Ring) :
    inclusion A k Y (f.algHom b) = inclusion A k X b :=
  congrArg (fun g => g.right.hom b) (colimit.w (diagram A k) f)

theorem exists_representative (x : Colim A k) :
    ∃ (X : PointedEtaleAlgebra A k) (b : X.Ring), inclusion A k X b = x := by
  let F := Under.forget (CommRingCat.of A) ⋙ forget CommRingCat.{0}
  have h := isColimitOfPreserves F (colimit.isColimit (diagram A k))
  exact Types.jointly_surjective_of_isColimit h x

theorem exists_common_representatives (s : Finset (Colim A k)) :
    ∃ X : PointedEtaleAlgebra A k, ∀ b ∈ s, b ∈ Set.range (inclusion A k X) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨X, _, _⟩ := exists_representative (0 : Colim A k)
    exact ⟨X, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨X, hX⟩ := ih
    obtain ⟨Y, b, hb⟩ := exists_representative a
    obtain ⟨Z, i, j, _⟩ := IsFilteredOrEmpty.cocone_objs X Y
    refine ⟨Z, fun c hc => ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact ⟨j.algHom b, (inclusion_map j b).trans hb⟩
    · obtain ⟨d, hd⟩ := hX c hc
      exact ⟨i.algHom d, (inclusion_map i d).trans hd⟩

theorem isUnit_of_specialize_ne_zero (x : Colim A k) (hx : specialize A k x ≠ 0) : IsUnit x := by
  obtain ⟨X, b, rfl⟩ := exists_representative x
  let T := Localization.Away b
  have hb : IsUnit (X.point b) := by
    apply isUnit_iff_ne_zero.mpr
    simpa only [specialize_inclusion] using hx
  let p : T →ₐ[A] k := IsLocalization.Away.liftAlgHom b hb
  obtain ⟨Y, e, he⟩ := exists_presentation p
  let i : X ⟶ Y := ⟨e.symm.toAlgHom.comp (IsScalarTower.toAlgHom A X.Ring T), by
    ext y
    change Y.point (e.symm (algebraMap X.Ring T y)) = X.point y
    simp [he, p]⟩
  rw [← inclusion_map i b]
  exact ((IsLocalization.Away.algebraMap_isUnit (S := T) b).map e.symm.toAlgHom).map (inclusion A k Y)

instance colimIsLocalRing : IsLocalRing (Colim A k) := by
  let ρ := specialize A k
  letI := ρ.toRingHom.domain_nontrivial
  refine IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add (fun a b hab => ?_)
  by_cases ha : ρ a = 0
  · right
    apply isUnit_of_specialize_ne_zero
    have hu := hab.map ρ
    rw [map_add, ha, zero_add] at hu
    exact hu.ne_zero
  · exact Or.inl (isUnit_of_specialize_ne_zero a ha)

theorem maximalIdeal_colim : IsLocalRing.maximalIdeal (Colim A k) =
    RingHom.ker (specialize A k).toRingHom := by
  ext x
  change x ∈ IsLocalRing.maximalIdeal (Colim A k) ↔ specialize A k x = 0
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  refine ⟨fun hn => ?_, fun hx hu => (hu.map (specialize A k)).ne_zero hx⟩
  by_contra hz
  exact hn (isUnit_of_specialize_ne_zero x hz)

end GlobalTheory.EtC.PointedEtaleAlgebra

#print axioms GlobalTheory.EtC.PointedEtaleAlgebra.maximalIdeal_colim
