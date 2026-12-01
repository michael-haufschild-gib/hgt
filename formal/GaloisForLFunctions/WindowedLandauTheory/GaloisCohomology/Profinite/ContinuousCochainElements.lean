import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCochains

/-! The comparison with inhomogeneous cochains preserves the differential and cocycle representatives. -/

namespace GroundTheory.ProfCoh

open CategoryTheory groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Rep.{u} k G} {p : ℕ}

variable (A) in

def cochainOf [IsDiscreteRep A] {i : ℕ} (a : (cochainsComplex A).X i) : (Fin i → G) → A :=
  (a : locallyConstantCochains A i).1

variable (A) in

def mkCochain [IsDiscreteRep A] {i : ℕ} (c : (Fin i → G) → A) (hc : IsLocallyConstant c) :
    (cochainsComplex A).X i :=
  (⟨c, hc⟩ : locallyConstantCochains A i)

variable [IsDiscreteRep A]

@[simp]
theorem cochainOf_mkCochain {i : ℕ} (c : (Fin i → G) → A) (hc : IsLocallyConstant c) :
    cochainOf A (mkCochain A c hc) = c :=
  rfl

theorem isLocallyConstant_cochainOf {i : ℕ} (a : (cochainsComplex A).X i) :
    IsLocallyConstant (cochainOf A a) :=
  (a : locallyConstantCochains A i).2

theorem cochainOf_injective {i : ℕ} : Function.Injective (cochainOf A (i := i)) :=
  fun _ _ h => Subtype.ext h

@[simp]
theorem cochainOf_add {i : ℕ} (a b : (cochainsComplex A).X i) :
    cochainOf A (a + b) = cochainOf A a + cochainOf A b :=
  rfl

@[simp]
theorem cochainOf_smul {i : ℕ} (c : k) (a : (cochainsComplex A).X i) :
    cochainOf A (c • a) = c • cochainOf A a :=
  rfl

@[simp]
theorem cochainOf_zero {i : ℕ} : cochainOf A (0 : (cochainsComplex A).X i) = 0 :=
  rfl

theorem cochainOf_d {i : ℕ} (a : (cochainsComplex A).X i) :
    cochainOf A ((cochainsComplex A).d i (i + 1) a) =
      (inhomogeneousCochains.d A i).hom (cochainOf A a) := by
  rw [cochainsComplex_d]
  rfl

variable (A p) in

noncomputable def cocycleι : cocycles A p →ₗ[k] (cochainsComplex A).X p :=
  ((cochainsComplex A).iCycles p).hom

theorem cocycleι_injective : Function.Injective (cocycleι A p) :=
  (ModuleCat.mono_iff_injective ((cochainsComplex A).iCycles p)).1 inferInstance

theorem d_cocycleι (x : cocycles A p) :
    (inhomogeneousCochains.d A p).hom (cochainOf A (cocycleι A p x)) = 0 := by
  rw [← cochainOf_d]
  have h := congrArg (fun φ => φ.hom x) ((cochainsComplex A).iCycles_d p (p + 1))
  exact congrArg (cochainOf A) h

theorem cochainOf_cocycleι_toCycles {i : ℕ} (a : (cochainsComplex A).X i) :
    cochainOf A (cocycleι A (i + 1) ((cochainsComplex A).toCycles i (i + 1) a)) =
      (inhomogeneousCochains.d A i).hom (cochainOf A a) := by
  rw [← cochainOf_d]
  exact congrArg (fun φ => cochainOf A (φ.hom a)) ((cochainsComplex A).toCycles_i i (i + 1))

theorem cohomologyπ_surjective (A : Rep.{u} k G) [IsDiscreteRep A] (p : ℕ) :
    Function.Surjective (cohomologyπ A p) :=
  (ModuleCat.epi_iff_surjective ((cochainsComplex A).homologyπ p)).1 inferInstance

theorem cohomologyπ_toCycles (A : Rep.{u} k G) [IsDiscreteRep A] (i p : ℕ)
    (a : (cochainsComplex A).X i) :
    cohomologyπ A p ((cochainsComplex A).toCycles i p a) = 0 :=
  congrArg (fun φ => φ.hom a) ((cochainsComplex A).toCycles_comp_homologyπ i p)

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.d_cocycleι

#print axioms GroundTheory.ProfCoh.cochainOf_cocycleι_toCycles
