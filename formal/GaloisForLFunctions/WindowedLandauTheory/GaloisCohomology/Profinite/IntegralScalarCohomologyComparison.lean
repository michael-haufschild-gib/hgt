import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-! Group cohomology is unchanged as an additive group when lifted integer scalars are replaced by integers. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory Limits groupCohomology

variable {Γ : Type} [Group Γ]

abbrev uliftIntToIntRep (M : Rep.{0} (ULift.{0} ℤ) Γ) : Rep.{0} ℤ Γ :=
  Rep.of (X := M.V)
    { toFun := fun g => (M.ρ g).toAddMonoidHom.toIntLinearMap
      map_one' := by
        ext x
        simp
      map_mul' := fun g h => by
        ext x
        simp [Module.End.mul_apply] }

theorem inhomogeneousCochains_d_uliftIntToIntRep (M : Rep.{0} (ULift.{0} ℤ) Γ) (i j : ℕ)
    (x : (Fin i → Γ) → M.V) :
    ((inhomogeneousCochains (uliftIntToIntRep M)).d i j).hom x =
      ((inhomogeneousCochains M).d i j).hom x := by
  rcases eq_or_ne (i + 1) j with rfl | h
  · rw [inhomogeneousCochains.d_def, inhomogeneousCochains.d_def]
    funext g
    have hs : ∀ k : ℕ, ((-1 : ULift.{0} ℤ) ^ k) = (((-1 : ℤ) ^ k : ℤ) : ULift.{0} ℤ) := fun k => by
      simp
    simp only [inhomogeneousCochains.d_hom_apply, hs, Int.cast_smul_eq_zsmul]
    rfl
  · have h' : ¬ (ComplexShape.up ℕ).Rel i j := h
    rw [HomologicalComplex.shape _ _ _ h', HomologicalComplex.shape _ _ _ h']
    rfl

def cochainsScULiftIntIso (M : Rep.{0} (ULift.{0} ℤ) Γ) (n : ℕ) :
    (forget₂ (ModuleCat.{0} (ULift.{0} ℤ)) Ab).mapShortComplex.obj ((inhomogeneousCochains M).sc n) ≅
      (forget₂ (ModuleCat.{0} ℤ) Ab).mapShortComplex.obj
        ((inhomogeneousCochains (uliftIntToIntRep M)).sc n) :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by
      ext x
      exact inhomogeneousCochains_d_uliftIntToIntRep M _ _ x)
    (by
      ext x
      exact inhomogeneousCochains_d_uliftIntToIntRep M _ _ x)

def forget₂HomologyIso {S₁ : ShortComplex (ModuleCat.{0} (ULift.{0} ℤ))}
    {S₂ : ShortComplex (ModuleCat.{0} ℤ)}
    (σ : (forget₂ (ModuleCat.{0} (ULift.{0} ℤ)) Ab).mapShortComplex.obj S₁ ≅
      (forget₂ (ModuleCat.{0} ℤ) Ab).mapShortComplex.obj S₂) :
    (ShortComplex.homologyFunctor _ ⋙ forget₂ (ModuleCat.{0} (ULift.{0} ℤ)) Ab).obj S₁ ≅
      (ShortComplex.homologyFunctor _ ⋙ forget₂ (ModuleCat.{0} ℤ) Ab).obj S₂ :=
  ((ShortComplex.homologyFunctorIso (forget₂ (ModuleCat.{0} (ULift.{0} ℤ)) Ab)).app S₁).symm ≪≫
    (ShortComplex.homologyFunctor Ab).mapIso σ ≪≫
    (ShortComplex.homologyFunctorIso (forget₂ (ModuleCat.{0} ℤ) Ab)).app S₂

theorem forget₂_homologyMap_comp_forget₂HomologyIso
    {S₁ T₁ : ShortComplex (ModuleCat.{0} (ULift.{0} ℤ))} {S₂ T₂ : ShortComplex (ModuleCat.{0} ℤ)}
    (φ₁ : S₁ ⟶ T₁) (φ₂ : S₂ ⟶ T₂)
    (σS : (forget₂ (ModuleCat.{0} (ULift.{0} ℤ)) Ab).mapShortComplex.obj S₁ ≅
      (forget₂ (ModuleCat.{0} ℤ) Ab).mapShortComplex.obj S₂)
    (σT : (forget₂ (ModuleCat.{0} (ULift.{0} ℤ)) Ab).mapShortComplex.obj T₁ ≅
      (forget₂ (ModuleCat.{0} ℤ) Ab).mapShortComplex.obj T₂)
    (h : (forget₂ (ModuleCat.{0} (ULift.{0} ℤ)) Ab).mapShortComplex.map φ₁ ≫ σT.hom =
      σS.hom ≫ (forget₂ (ModuleCat.{0} ℤ) Ab).mapShortComplex.map φ₂) :
    (ShortComplex.homologyFunctor _ ⋙ forget₂ (ModuleCat.{0} (ULift.{0} ℤ)) Ab).map φ₁ ≫
        (forget₂HomologyIso σT).hom =
      (forget₂HomologyIso σS).hom ≫
        (ShortComplex.homologyFunctor _ ⋙ forget₂ (ModuleCat.{0} ℤ) Ab).map φ₂ := by
  let F₁ := forget₂ (ModuleCat.{0} (ULift.{0} ℤ)) Ab
  let F₂ := forget₂ (ModuleCat.{0} ℤ) Ab
  let H := ShortComplex.homologyFunctor Ab
  let iS := (ShortComplex.homologyFunctorIso F₁).inv.app S₁
  let iT := (ShortComplex.homologyFunctorIso F₁).inv.app T₁
  let jS := (ShortComplex.homologyFunctorIso F₂).hom.app S₂
  let jT := (ShortComplex.homologyFunctorIso F₂).hom.app T₂
  let f₁ := (ShortComplex.homologyFunctor _ ⋙ F₁).map φ₁
  let f₂ := (ShortComplex.homologyFunctor _ ⋙ F₂).map φ₂
  let g₁ := (F₁.mapShortComplex ⋙ H).map φ₁
  let g₂ := (F₂.mapShortComplex ⋙ H).map φ₂
  have n1 : f₁ ≫ iT = iS ≫ g₁ := (ShortComplex.homologyFunctorIso F₁).inv.naturality φ₁
  have n2 : g₂ ≫ jT = jS ≫ f₂ := (ShortComplex.homologyFunctorIso F₂).hom.naturality φ₂
  let hS : (F₁.mapShortComplex ⋙ H).obj S₁ ⟶ (F₂.mapShortComplex ⋙ H).obj S₂ := H.map σS.hom
  let hT : (F₁.mapShortComplex ⋙ H).obj T₁ ⟶ (F₂.mapShortComplex ⋙ H).obj T₂ := H.map σT.hom
  have n3 : g₁ ≫ hT = hS ≫ g₂ :=
    (H.map_comp _ _).symm.trans ((congrArg H.map h).trans (H.map_comp _ _))
  change f₁ ≫ (iT ≫ hT) ≫ jT = ((iS ≫ hS) ≫ jS) ≫ f₂
  calc
    _ = f₁ ≫ iT ≫ hT ≫ jT := congrArg (fun f => f₁ ≫ f) (Category.assoc iT hT jT)
    _ = iS ≫ g₁ ≫ hT ≫ jT :=
      (Category.assoc f₁ iT (hT ≫ jT)).symm.trans
        ((congrArg (fun f => f ≫ hT ≫ jT) n1).trans (Category.assoc iS g₁ (hT ≫ jT)))
    _ = iS ≫ hS ≫ g₂ ≫ jT :=
      congrArg (fun f => iS ≫ f) ((Category.assoc g₁ hT jT).symm.trans
        ((congrArg (fun f => f ≫ jT) n3).trans (Category.assoc hS g₂ jT)))
    _ = iS ≫ hS ≫ jS ≫ f₂ := congrArg (fun f => iS ≫ hS ≫ f) n2
    _ = _ := ((Category.assoc (iS ≫ hS) jS f₂).trans (Category.assoc iS hS (jS ≫ f₂))).symm

def groupCohomologyULiftIntIso (M : Rep.{0} (ULift.{0} ℤ) Γ) (n : ℕ) :
    (forget₂ (ModuleCat.{0} (ULift.{0} ℤ)) Ab).obj (groupCohomology M n) ≅
      (forget₂ (ModuleCat.{0} ℤ) Ab).obj (groupCohomology (uliftIntToIntRep M) n) :=
  forget₂HomologyIso (cochainsScULiftIntIso M n)

def groupCohomologyULiftIntAddEquiv (M : Rep.{0} (ULift.{0} ℤ) Γ) (n : ℕ) :
    groupCohomology M n ≃+ groupCohomology (uliftIntToIntRep M) n :=
  (groupCohomologyULiftIntIso M n).addCommGroupIsoToAddEquiv

theorem groupCohomologyULiftIntAddEquiv_map_subtype (M : Rep.{0} (ULift.{0} ℤ) Γ) (S : Subgroup Γ)
    (n : ℕ) (x : groupCohomology M n) :
    groupCohomologyULiftIntAddEquiv (Rep.res S.subtype M) n
        ((groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype M)) n).hom x) =
      (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype (uliftIntToIntRep M))) n).hom
        (groupCohomologyULiftIntAddEquiv M n x) := by
  have key := forget₂_homologyMap_comp_forget₂HomologyIso
    ((HomologicalComplex.shortComplexFunctor _ _ n).map
      (groupCohomology.cochainsMap S.subtype (𝟙 (Rep.res S.subtype M))))
    ((HomologicalComplex.shortComplexFunctor _ _ n).map
      (groupCohomology.cochainsMap S.subtype (𝟙 (Rep.res S.subtype (uliftIntToIntRep M)))))
    (cochainsScULiftIntIso M n) (cochainsScULiftIntIso (Rep.res S.subtype M) n) (by
      ext x <;> rfl)
  exact congrArg (fun f => f.hom x) key

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.groupCohomologyULiftIntAddEquiv_map_subtype
