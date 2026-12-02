import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IdeleFieldEquivalence
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.DiscreteGaloisModules
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CohomologyExactSequence

/-! Units, ideles and idele classes form an equivariant short exact sequence
for a finite extension of number fields. -/

namespace GroundTheory.ProfCoh

open CategoryTheory NumberField GlobalTheory.Reciprocity

noncomputable section

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

instance ideleGroup_galoisAction : MulDistribMulAction Gal(L/K) (IdeleGroup L) where
  smul σ := IdeleGroup.equivOfRingEquiv σ.toRingEquiv
  one_smul x := IdeleGroup.equivOfRingEquiv_refl x
  mul_smul σ τ x := (IdeleGroup.equivOfRingEquiv_trans τ.toRingEquiv σ.toRingEquiv x).symm
  smul_mul σ := map_mul (IdeleGroup.equivOfRingEquiv σ.toRingEquiv)
  smul_one σ := map_one (IdeleGroup.equivOfRingEquiv σ.toRingEquiv)

instance ideleClassGroup_galoisAction : MulDistribMulAction Gal(L/K) (IdeleClassGroup L) where
  smul σ := IdeleClassGroup.equivOfRingEquiv σ.toRingEquiv
  one_smul x := IdeleClassGroup.equivOfRingEquiv_refl x
  mul_smul σ τ x := (IdeleClassGroup.equivOfRingEquiv_trans τ.toRingEquiv σ.toRingEquiv x).symm
  smul_mul σ := map_mul (IdeleClassGroup.equivOfRingEquiv σ.toRingEquiv)
  smul_one σ := map_one (IdeleClassGroup.equivOfRingEquiv σ.toRingEquiv)

abbrev finiteIdeleRep : Rep ℤ Gal(L/K) := Rep.ofMulDistribMulAction Gal(L/K) (IdeleGroup L)

abbrev ideleClassRep : Rep ℤ Gal(L/K) := Rep.ofMulDistribMulAction Gal(L/K) (IdeleClassGroup L)

instance [FiniteDimensional K L] : IsDiscreteRep (finiteIdeleRep K L) := by
  letI := krullTopology_discreteTopology_of_finiteDimensional K L
  exact ⟨fun _ => isOpen_discrete _⟩

instance [FiniteDimensional K L] : IsDiscreteRep (ideleClassRep K L) := by
  letI := krullTopology_discreteTopology_of_finiteDimensional K L
  exact ⟨fun _ => isOpen_discrete _⟩

theorem ideleClass_smul_mk (σ : Gal(L/K)) (x : IdeleGroup L) :
    σ • IdeleClassGroup.mk L x = IdeleClassGroup.mk L (σ • x) :=
  IdeleClassGroup.equivOfRingEquiv_mk σ.toRingEquiv x

theorem ideleGroup_smul_diagonal (σ : Gal(L/K)) (a : Lˣ) :
    σ • IdeleGroup.diagonal L a = IdeleGroup.diagonal L (σ • a) :=
  IdeleGroup.equivOfRingEquiv_diagonal σ.toRingEquiv a

theorem ideleGroup_smul_extension (σ : Gal(L/K)) (x : IdeleGroup K) :
    σ • IdeleGroup.extension K L x = IdeleGroup.extension K L x := by
  change IdeleGroup.equivOfRingEquiv σ.toRingEquiv (IdeleGroup.extension K L x) = _
  rw [IdeleGroup.equivOfRingEquiv_extension (RingEquiv.refl K) σ.toRingEquiv
    (fun a => (σ.commutes a).symm), IdeleGroup.equivOfRingEquiv_refl]

theorem ideleClass_smul_extension (σ : Gal(L/K)) (c : IdeleClassGroup K) :
    σ • IdeleClassGroup.extension K L c = IdeleClassGroup.extension K L c := by
  obtain ⟨x, rfl⟩ := IdeleClassGroup.mk_surjective K c
  rw [IdeleClassGroup.extension_mk, ideleClass_smul_mk K L, ideleGroup_smul_extension K L]

def finiteIdeleDiagMor : galUnitsZ K L ⟶ finiteIdeleRep K L :=
  Rep.ofHom ⟨(IdeleGroup.diagonal L).toAdditive.toIntLinearMap, fun σ => LinearMap.ext fun a => by
    apply Additive.toMul.injective
    exact (IdeleGroup.equivOfRingEquiv_diagonal σ.toRingEquiv a.toMul).symm⟩

def finiteIdeleClassMor : finiteIdeleRep K L ⟶ ideleClassRep K L :=
  Rep.ofHom ⟨(IdeleClassGroup.mk L).toAdditive.toIntLinearMap, fun σ => LinearMap.ext fun x => by
    apply Additive.toMul.injective
    exact (IdeleClassGroup.equivOfRingEquiv_mk σ.toRingEquiv x.toMul).symm⟩

def finiteIdeleShortExactSequence : ShortComplex (Rep ℤ Gal(L/K)) :=
  ShortComplex.mk (finiteIdeleDiagMor K L) (finiteIdeleClassMor K L) (by
    ext a
    exact congrArg Additive.ofMul (IdeleClassGroup.mk_diagonal L a.toMul))

theorem finiteIdeleShortExactSequence_shortExact : (finiteIdeleShortExactSequence K L).ShortExact := by
  refine shortExact_of_injective_of_surjective (finiteIdeleShortExactSequence K L)
    (IdeleGroup.diagonal_injective L) (fun x hx => ?_) (IdeleClassGroup.mk_surjective L)
  have h : IdeleClassGroup.mk L x.toMul = 1 := congrArg Additive.toMul hx
  obtain ⟨a, ha⟩ := (QuotientGroup.eq_one_iff _).1 h
  exact ⟨Additive.ofMul a, congrArg Additive.ofMul ha⟩

theorem exists_fixed_idele_of_fixed_class (c : IdeleClassGroup L)
    (hc : ∀ σ : Gal(L/K), σ • c = c) :
    ∃ x : IdeleGroup L, (∀ σ : Gal(L/K), σ • x = x) ∧ IdeleClassGroup.mk L x = c := by
  obtain ⟨x, rfl⟩ := IdeleClassGroup.mk_surjective L c
  have hprincipal (σ : Gal(L/K)) : ∃ a : Lˣ, σ • x = x * IdeleGroup.diagonal L a := by
    have h := hc σ
    rw [ideleClass_smul_mk K L] at h
    obtain ⟨a, ha⟩ := QuotientGroup.eq.1 h.symm
    exact ⟨a, by rw [ha, mul_inv_cancel_left]⟩
  choose a ha using hprincipal
  have hcoc : groupCohomology.IsMulCocycle₁ a := by
    intro σ τ
    apply IdeleGroup.diagonal_injective L
    apply mul_left_cancel (a := x)
    rw [← ha, mul_smul, ha τ, smul_mul', ha σ, ideleGroup_smul_diagonal K L,
      map_mul, mul_assoc, mul_comm (IdeleGroup.diagonal L (a σ))]
  obtain ⟨b, hb⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units a hcoc
  refine ⟨x * (IdeleGroup.diagonal L b)⁻¹, fun σ => ?_, ?_⟩
  · rw [smul_mul', smul_inv', ha σ, ideleGroup_smul_diagonal K L,
      ← hb σ, map_div, div_eq_mul_inv, mul_assoc x, mul_inv_cancel_comm]
  · rw [map_mul, map_inv, IdeleClassGroup.mk_diagonal, inv_one]
    exact mul_one (IdeleClassGroup.mk L x)

end

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.finiteIdeleShortExactSequence_shortExact
