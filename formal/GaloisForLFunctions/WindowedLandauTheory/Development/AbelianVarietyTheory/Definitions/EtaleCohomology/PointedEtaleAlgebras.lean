import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Filtered.Basic

/-! Étale algebras pointed in a field form a filtered category.
Finite polynomial quotient presentations give a small indexing type. -/

noncomputable section

open CategoryTheory

namespace GlobalTheory.EtC

variable (A k : Type) [CommRing A] [Field k] [Algebra A k]

structure PointedEtaleAlgebra where
  arity : ℕ
  relations : Ideal (MvPolynomial (Fin arity) A)
  etale : Algebra.Etale A (MvPolynomial (Fin arity) A ⧸ relations)
  point : (MvPolynomial (Fin arity) A ⧸ relations) →ₐ[A] k

namespace PointedEtaleAlgebra

abbrev Ring (X : PointedEtaleAlgebra A k) :=
  MvPolynomial (Fin X.arity) A ⧸ X.relations

instance (X : PointedEtaleAlgebra A k) : Algebra.Etale A X.Ring := X.etale

variable {A k}

structure Arrow (X Y : PointedEtaleAlgebra A k) where
  algHom : X.Ring →ₐ[A] Y.Ring
  point_eq : Y.point.comp algHom = X.point

@[ext] theorem Arrow.ext_algHom {X Y : PointedEtaleAlgebra A k} {f g : Arrow X Y}
    (h : f.algHom = g.algHom) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance : Category (PointedEtaleAlgebra A k) where
  Hom X Y := Arrow X Y
  id X := ⟨AlgHom.id A X.Ring, X.point.comp_id⟩
  comp f g := ⟨g.algHom.comp f.algHom, by rw [← AlgHom.comp_assoc, g.point_eq, f.point_eq]⟩

theorem map_point {X Y : PointedEtaleAlgebra A k} (f : X ⟶ Y) (b : X.Ring) :
    Y.point (f.algHom b) = X.point b :=
  DFunLike.congr_fun f.point_eq b

/-- Every pointed étale algebra has a representative in the small category. -/
theorem exists_presentation {B : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B]
    (p : B →ₐ[A] k) :
    ∃ (X : PointedEtaleAlgebra A k) (e : X.Ring ≃ₐ[A] B), X.point = p.comp e.toAlgHom := by
  obtain ⟨n, f, hf⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'').mp
    (inferInstance : Algebra.FiniteType A B)
  let e := Ideal.quotientKerAlgEquivOfSurjective hf
  exact ⟨⟨n, RingHom.ker f.toRingHom, Algebra.Etale.of_equiv e.symm, p.comp e.toAlgHom⟩, e, rfl⟩

open scoped TensorProduct

private theorem exists_upper (X Y : PointedEtaleAlgebra A k) :
    ∃ (Z : PointedEtaleAlgebra A k) (_ : X ⟶ Z) (_ : Y ⟶ Z), True := by
  let p : X.Ring ⊗[A] Y.Ring →ₐ[A] k :=
    Algebra.TensorProduct.lift X.point Y.point (fun _ _ => Commute.all _ _)
  letI : Algebra.Etale A (X.Ring ⊗[A] Y.Ring) :=
    Algebra.Etale.comp A X.Ring (X.Ring ⊗[A] Y.Ring)
  obtain ⟨Z, e, he⟩ := exists_presentation (B := X.Ring ⊗[A] Y.Ring) p
  refine ⟨Z, ⟨e.symm.toAlgHom.comp Algebra.TensorProduct.includeLeft, ?_⟩,
    ⟨e.symm.toAlgHom.comp Algebra.TensorProduct.includeRight, ?_⟩, trivial⟩
  · ext x
    change Z.point (e.symm (x ⊗ₜ[A] (1 : Y.Ring))) = X.point x
    simp [he, p]
  · ext y
    change Z.point (e.symm ((1 : X.Ring) ⊗ₜ[A] y)) = Y.point y
    simp [he, p]

/-- Localizing away from the separating idempotent of the diagonal
makes two maps with the same pointed specialization agree. -/
private theorem exists_equalizing {X Y : PointedEtaleAlgebra A k} (f g : X ⟶ Y) :
    ∃ (Z : PointedEtaleAlgebra A k) (h : Y ⟶ Z), f ≫ h = g ≫ h := by
  obtain ⟨t, ht, ht₁⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct
    (R := A) (S := X.Ring)).mp inferInstance
  let μ : X.Ring ⊗[A] X.Ring →ₐ[A] Y.Ring :=
    Algebra.TensorProduct.lift f.algHom g.algHom (fun _ _ => Commute.all _ _)
  let d := μ t
  have hμ : Y.point.comp μ = X.point.comp (Algebra.TensorProduct.lmul' A) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp [μ, map_point f, map_point g, Algebra.TensorProduct.lmul'_apply_tmul]
  have hd : Y.point d = 1 := by
    have h := DFunLike.congr_fun hμ t
    change Y.point (μ t) = X.point (Algebra.TensorProduct.lmul' A t) at h
    rw [ht₁, map_one] at h
    exact h
  let T := Localization.Away d
  let u := IsScalarTower.toAlgHom A Y.Ring T
  let q : T →ₐ[A] k := IsLocalization.Away.liftAlgHom d (show IsUnit (Y.point d) from hd ▸ isUnit_one)
  obtain ⟨Z, e, he⟩ := exists_presentation q
  let h : Y ⟶ Z := ⟨e.symm.toAlgHom.comp u, by
    ext b
    change Z.point (e.symm (algebraMap Y.Ring T b)) = Y.point b
    simp [he, q]⟩
  refine ⟨Z, h, Arrow.ext_algHom (AlgHom.ext fun b => e.injective ?_)⟩
  change e (e.symm (u (f.algHom b))) = e (e.symm (u (g.algHom b)))
  simp only [AlgEquiv.apply_symm_apply]
  have heq := congrArg (fun t => u (μ t)) (ht b)
  simp only [map_mul, map_sub, map_zero, μ, Algebra.TensorProduct.lift_tmul,
    map_one, one_mul, mul_one] at heq
  have hunit : IsUnit (u d) := IsLocalization.Away.algebraMap_isUnit d
  exact (sub_eq_zero.mp (hunit.mul_left_eq_zero.mp heq)).symm

instance : IsFiltered (PointedEtaleAlgebra A k) where
  cocone_objs := exists_upper
  cocone_maps := fun {X Y} f g => exists_equalizing (X := X) (Y := Y) f g
  nonempty := by
    obtain ⟨X, -, -⟩ := exists_presentation (Algebra.ofId A k)
    exact ⟨X⟩

/-- The algebra diagram with its maps from the base ring. -/
def diagram (A k : Type) [CommRing A] [Field k] [Algebra A k] :
    PointedEtaleAlgebra A k ⥤ Under (CommRingCat.of A) where
  obj X := Under.mk (CommRingCat.ofHom (algebraMap A X.Ring))
  map f := Under.homMk (CommRingCat.ofHom f.algHom.toRingHom) (by
    ext a
    exact f.algHom.commutes a)
  map_id X := by ext; rfl
  map_comp f g := by ext; rfl

end PointedEtaleAlgebra

end GlobalTheory.EtC
