import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisUnitRefinement
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteInflationRestriction
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisUnitCohomologyOne

/-! Hilbert 90 makes degree-two inflation of the units of a Galois tower injective. -/

namespace GroundTheory.ProfCoh

open CategoryTheory Limits groupCohomology IntermediateField

universe u

section Surjective

variable {k Q P : Type u} [CommRing k] [Group Q] [Group P]

theorem exists_cohomologyIso_comp_inflation (f : Q →* P) (hf : Function.Surjective f)
    {B : Rep.{u} k P} {A : Rep.{u} k Q} (φ : Rep.res f B ⟶ A) (hφ : Function.Injective φ.hom)
    (hrange : ∀ a : A, (∀ s ∈ f.ker, A.ρ s a = a) → ∃ b, φ.hom b = a)
    (n : ℕ) :
    ∃ e : groupCohomology B n ≅ groupCohomology (A.quotientToInvariants f.ker) n,
      groupCohomology.map f φ n = e.hom ≫ GroundTheory.GroupCoh.inflation A f.ker n := by
  let S := f.ker
  let e : Q ⧸ S ≃* P := QuotientGroup.quotientKerEquivOfSurjective f hf
  have hmem : ∀ b : B, φ.hom b ∈ Representation.invariants (A.ρ.comp S.subtype) := by
    intro b s
    have hc := Rep.hom_comm_apply φ (s : Q) b
    have hs : f (s : Q) = 1 := s.2
    change φ.hom (B.ρ (f s) b) = A.ρ s (φ.hom b) at hc
    rw [hs, map_one, Module.End.one_apply] at hc
    exact hc.symm
  let ψ : B →ₗ[k] Representation.invariants (A.ρ.comp S.subtype) :=
    LinearMap.codRestrict _ φ.hom.toLinearMap hmem
  have hψ : Function.Bijective ψ := by
    refine ⟨fun b b' hb => hφ (congrArg Subtype.val hb), fun a => ?_⟩
    obtain ⟨b, hb⟩ := hrange a.1 fun s hs => a.2 ⟨s, hs⟩
    exact ⟨b, Subtype.ext hb⟩
  let e' : B.V ≃ₗ[k] (A.quotientToInvariants S).V := LinearEquiv.ofBijective ψ hψ
  have he : ∀ p, e'.toLinearMap ∘ₗ B.ρ p =
      (A.quotientToInvariants S).ρ (e.symm p) ∘ₗ e'.toLinearMap := by
    intro p
    obtain ⟨q, rfl⟩ := hf p
    have hq : e.symm (f q) = (q : Q ⧸ S) := (MulEquiv.symm_apply_eq e).2 rfl
    refine LinearMap.ext fun b => Subtype.ext ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hq]
    exact Rep.hom_comm_apply φ q b
  refine ⟨groupCohomology.mapIso e.symm e' he n, ?_⟩
  rw [groupCohomology.mapIso_hom, ← groupCohomology.map_comp]
  exact groupCohomology.map_congr (MonoidHom.ext fun q => rfl) (LinearMap.ext fun b => rfl) n


theorem map_two_injective_of_surjective (f : Q →* P) (hf : Function.Surjective f)
    {B : Rep.{u} k P} {A : Rep.{u} k Q} (φ : Rep.res f B ⟶ A) (hφ : Function.Injective φ.hom)
    (hrange : ∀ a : A, (∀ s ∈ f.ker, A.ρ s a = a) → ∃ b, φ.hom b = a)
    (h1 : IsZero (groupCohomology (Rep.res f.ker.subtype A) 1)) :
    Function.Injective (groupCohomology.map f φ 2).hom := by
  obtain ⟨I, hfac⟩ := exists_cohomologyIso_comp_inflation f hf φ hφ hrange 2
  have hI : Function.Injective I.hom.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  rw [hfac, ModuleCat.hom_comp, LinearMap.coe_comp]
  exact (GroundTheory.GroupCoh.inflation_two_injective (A := A) (S := f.ker) h1).comp hI

end Surjective

section Tower

variable (K E F : Type u) [Field K] [Field E] [Field F] [Algebra K E] [Algebra K F] [Algebra E F]
  [IsScalarTower K E F] [Normal K E]

def galTowerKerHom : Gal(F/E) →* (AlgEquiv.restrictNormalHom (F := K) (K₁ := F) E).ker where
  toFun τ := ⟨τ.restrictScalars K, MonoidHom.mem_ker.2 <| AlgEquiv.ext fun x =>
    (algebraMap E F).injective <|
      (AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) E x).trans (τ.commutes x)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def galTowerKerEquiv :
    Gal(F/E) ≃* (AlgEquiv.restrictNormalHom (F := K) (K₁ := F) E).ker :=
  MulEquiv.ofBijective (galTowerKerHom K E F)
    ⟨fun τ τ' hτ => AlgEquiv.ext fun x =>
        congrArg (fun σ : (AlgEquiv.restrictNormalHom (F := K) (K₁ := F) E).ker => σ.1 x) hτ,
      fun σ => ⟨AlgEquiv.ofRingEquiv (f := (σ.1 : F ≃ₐ[K] F).toRingEquiv) fun x => by
          have hx := AlgEquiv.restrictNormal_commutes σ.1 E x
          have h1 : σ.1.restrictNormal E = 1 := MonoidHom.mem_ker.1 σ.2
          rw [h1] at hx
          exact hx.symm, Subtype.ext (AlgEquiv.ext fun _ => rfl)⟩⟩

@[simp]
theorem coe_galTowerKerEquiv_apply (τ : Gal(F/E)) (x : F) :
    ((galTowerKerEquiv K E F τ : Gal(F/K)) : F → F) x = τ x :=
  rfl

theorem isZero_groupCohomology_one_ker_galUnits [FiniteDimensional K F] :
    IsZero (groupCohomology (Rep.res (AlgEquiv.restrictNormalHom (F := K) (K₁ := F) E).ker.subtype
      (galUnits.{u} K F)) 1) := by
  have : FiniteDimensional E F := Module.Finite.of_restrictScalars_finite K E F
  exact (isZero_groupCohomology_one_galUnits E F).of_iso
    (groupCohomology.mapIso (galTowerKerEquiv K E F) (LinearEquiv.refl _ _)
      (fun _ => LinearMap.ext fun _ => rfl) 1).symm

theorem unitsTowerHom_injective : Function.Injective (unitsTowerHom K E F).hom := fun _ _ hab =>
  Additive.toMul.injective <| Units.ext <| (algebraMap E F).injective <|
    congrArg (fun v : Additive Fˣ => ((Additive.toMul v : Fˣ) : F)) hab

theorem exists_unitsTowerHom_eq [FiniteDimensional K F] [IsGalois K F] (a : Additive Fˣ)
    (ha : ∀ s ∈ (AlgEquiv.restrictNormalHom (F := K) (K₁ := F) E).ker,
      (galUnits.{u} K F).ρ s a = a) :
    ∃ b, (unitsTowerHom K E F).hom b = a := by
  have : FiniteDimensional E F := Module.Finite.of_restrictScalars_finite K E F
  have : IsGalois E F := IsGalois.tower_top_of_isGalois K E F
  have hfix : ((Additive.toMul a : Fˣ) : F) ∈ Set.range (algebraMap E F) :=
    (IsGalois.mem_range_algebraMap_iff_fixed _).2 fun τ =>
      congrArg (fun v : Additive Fˣ => ((Additive.toMul v : Fˣ) : F))
        (ha _ (galTowerKerEquiv K E F τ).2)
  obtain ⟨x, hx⟩ := hfix
  have hx0 : x ≠ 0 := fun h0 => (Additive.toMul a : Fˣ).ne_zero (by rw [← hx, h0, map_zero])
  exact ⟨Additive.ofMul (Units.mk0 x hx0), Additive.toMul.injective (Units.ext hx)⟩

theorem unitsInflationTower_two_injective [FiniteDimensional K F] [IsGalois K F] :
    Function.Injective (unitsInflationTower K E F 2).hom :=
  map_two_injective_of_surjective _ (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := E) F)
    (unitsTowerHom K E F) (unitsTowerHom_injective K E F) (exists_unitsTowerHom_eq K E F)
    (isZero_groupCohomology_one_ker_galUnits K E F)

end Tower

section LE

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {E F : IntermediateField K L}
  (h : E ≤ F)

theorem unitsInflationOfLE_two_injective [Normal K E] [FiniteDimensional K F] [IsGalois K F] :
    Function.Injective (unitsInflationOfLE h 2).hom := by
  let : Algebra E F := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq' rfl
  exact unitsInflationTower_two_injective K E F

end LE

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.unitsInflationOfLE_two_injective
