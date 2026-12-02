import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.GaloisPlaceFibres
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.RestrictedIdeleClassSequence

/-! At a Galois-stable set of finite places, the S-units, S-ideles and
idele classes form an equivariant exact sequence. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain IdeleGroup GaloisForLFunctions GroundTheory.ProfCoh

attribute [local instance] primeMulAction

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem IdeleGroup.ord_galois_smul (σ : Gal(L/K)) (w : HeightOneSpectrum (𝓞 L)) (x : IdeleGroup L) :
    ord w (σ • x) = ord (comapFinitePlace σ w) x := by
  change -WithZero.log (Valued.v (finiteProj w (σ • x) : w.adicCompletion L)) =
    -WithZero.log (Valued.v (finiteProj (comapFinitePlace σ w) x : (comapFinitePlace σ w).adicCompletion L))
  rw [coe_finiteProj_smul, valued_finiteConjugateMap]

def galoisPrimesAbove (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (S : Finset (HeightOneSpectrum (𝓞 K))) :
    SubMulAction Gal(L/K) (HeightOneSpectrum (𝓞 L)) where
  carrier := {w | w.under (𝓞 K) ∈ S}
  smul_mem' σ w hw := by
    have h := under_comapFinitePlace σ⁻¹ w
    rw [comapFinitePlace_eq_inv_smul, inv_inv] at h
    change (σ • w).under (𝓞 K) ∈ S
    rwa [h]

instance finite_galoisPrimesAbove (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finite (galoisPrimesAbove K L S) := by
  have h : {w : HeightOneSpectrum (𝓞 L) | w.under (𝓞 K) ∈ S}.Finite := by
    apply Set.Finite.subset (Set.Finite.biUnion S.finite_toSet
      (fun v _ => (finitePlacesAbove L v).finite_toSet))
    intro w hw
    exact Set.mem_biUnion hw ((mem_finitePlacesAbove L (w.under (𝓞 K)) w).2 ⟨rfl⟩)
  exact h.to_subtype

variable (S : SubMulAction Gal(L/K) (HeightOneSpectrum (𝓞 L)))

theorem galois_smul_mem_sIdeles (σ : Gal(L/K)) {x : IdeleGroup L}
    (hx : x ∈ sIdeles (S : Set (HeightOneSpectrum (𝓞 L)))) :
    σ • x ∈ sIdeles (S : Set (HeightOneSpectrum (𝓞 L))) := by
  intro w hw
  rw [ord_galois_smul]
  apply hx
  intro h
  have h' := S.smul_mem σ h
  rw [comapFinitePlace_eq_inv_smul, smul_inv_smul] at h'
  exact hw h'

abbrev sIdelesGaloisAction :
    MulDistribMulAction Gal(L/K) (sIdeles (S : Set (HeightOneSpectrum (𝓞 L)))) := by
  let H := sIdeles (S : Set (HeightOneSpectrum (𝓞 L)))
  letI : SMul Gal(L/K) H := ⟨fun σ x => ⟨σ • x.val, galois_smul_mem_sIdeles S σ x.2⟩⟩
  exact H.subtype_injective.mulDistribMulAction H.subtype fun _ _ => rfl

abbrev sUnitsGaloisAction :
    MulDistribMulAction Gal(L/K)
      ((sIdeles (S : Set (HeightOneSpectrum (𝓞 L)))).comap (diagonal L)) := by
  let H := (sIdeles (S : Set (HeightOneSpectrum (𝓞 L)))).comap (diagonal L)
  letI : SMul Gal(L/K) H := ⟨fun σ x => ⟨σ • x.val, by
    change diagonal L (σ • x.val) ∈ sIdeles (S : Set (HeightOneSpectrum (𝓞 L)))
    rw [← ideleGroup_smul_diagonal K L σ]
    exact galois_smul_mem_sIdeles S σ x.2⟩⟩
  exact H.subtype_injective.mulDistribMulAction H.subtype fun _ _ => rfl

section Equivariance

local instance : MulDistribMulAction Gal(L/K) (sIdeles (S : Set (HeightOneSpectrum (𝓞 L)))) :=
  sIdelesGaloisAction S
local instance : MulDistribMulAction Gal(L/K)
    ((sIdeles (S : Set (HeightOneSpectrum (𝓞 L)))).comap (diagonal L)) :=
  sUnitsGaloisAction S

theorem sUnitsToSIdeles_smul (σ : Gal(L/K)) (x :
    (sIdeles (S : Set (HeightOneSpectrum (𝓞 L)))).comap (diagonal L)) :
    sUnitsToSIdeles _ (σ • x) = σ • sUnitsToSIdeles _ x :=
  Subtype.ext (ideleGroup_smul_diagonal K L σ x.val).symm

theorem sIdelesToClasses_smul (σ : Gal(L/K)) (x : sIdeles (S : Set (HeightOneSpectrum (𝓞 L)))) :
    sIdelesToClasses _ (σ • x) = σ • sIdelesToClasses _ x :=
  (ideleClass_smul_mk K L σ x.val).symm

end Equivariance

end GlobalTheory.Reciprocity
