import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.AbsoluteBrauerDiagonalInjective
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.NumberFieldBrauerLocalSplitting

/-! A finite extension splits a Brauer class when its local degrees
annihilate all finite invariants and its infinite restrictions vanish. -/

namespace GroundTheory.ProfCoh

open CategoryTheory NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField
open GlobalTheory.Reciprocity
open scoped DirectSum NumberField.LiesOver GlobalTheory.Reciprocity.AdicLiesOver
open scoped GlobalTheory.Reciprocity GlobalTheory.CompanionTheory.LocalField

local notation "ℚ̄" => AlgebraicClosure ℚ

variable {K E : FiniteSubfield} [Fact (K ≤ E)]

local instance (B : FiniteSubfield) : IsGalois B.1 ℚ̄ :=
  IsGalois.tower_top_of_isGalois ℚ B.1 ℚ̄

local instance : IsScalarTower K.1 E.1 ℚ̄ := .of_algebraMap_eq fun _ => rfl

local instance (B : FiniteSubfield) (v : HeightOneSpectrum (𝓞 B.1)) :
    CharZero (v.adicCompletion B.1) :=
  charZero_of_injective_algebraMap (algebraMap B.1 (v.adicCompletion B.1)).injective

theorem brauerRes_eq_zero_of_dvd_localDegree (x : galoisBrauerGroup K.1 ℚ̄)
    (m : ℕ) (hm : m • x = 0)
    (hinf : ∀ v : InfinitePlace K.1, absoluteBrauerDiagonal K x (.inl v) = 0)
    (hfin : ∀ v : HeightOneSpectrum (𝓞 K.1), absoluteBrauerDiagonal K x (.inr v) ≠ 0 →
      ∀ w : finitePlacesAbove E.1 v,
        m ∣ Module.finrank (v.adicCompletion K.1) (w.val.adicCompletion E.1)) :
    (brauerRes K.1 E.1 ℚ̄).hom x = 0 := by
  apply absoluteBrauerDiagonal_injective E
  rw [map_zero]
  apply DFinsupp.ext
  intro u
  change absoluteBrauerDiagonal E ((brauerRes K.1 E.1 ℚ̄).hom x) u = 0
  rw [absoluteBrauerDiagonal_apply]
  rcases u with w | w
  · let v := w.comap (algebraMap K.1 E.1)
    let w' : infinitePlacesAbove E.1 v :=
      ⟨w, (mem_infinitePlacesAbove E.1 v w).2 ⟨rfl⟩⟩
    apply infinitePlace_brauerRes_eq_zero_of_eq_zero v w' x
    exact (absoluteBrauerDiagonal_apply (K := K) x (.inl v)).symm.trans (hinf v)
  · let v := w.under (𝓞 K.1)
    letI : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
    let w' : finitePlacesAbove E.1 v :=
      ⟨w, (mem_finitePlacesAbove E.1 v w).2 ⟨rfl⟩⟩
    apply finitePlace_brauerRes_eq_zero_of_finrank_smul v w' x
    let Fᵥ := v.adicCompletion K.1
    let E𝓌 := w.adicCompletion E.1
    let b := absoluteBrauerDiagonal K x (.inr v)
    let inv := brauerInvOfIsSepClosure Fᵥ (AlgebraicClosure Fᵥ)
    have hdiag : b = (brauerMapAlong K.1 Fᵥ ℚ̄ (AlgebraicClosure Fᵥ)
        (idelePlaceLocalEmbedding (.inr v))).hom x :=
      absoluteBrauerDiagonal_apply (K := K) x (.inr v)
    change Module.finrank Fᵥ E𝓌 •
      inv ((brauerMapAlong K.1 Fᵥ ℚ̄ (AlgebraicClosure Fᵥ)
        (idelePlaceLocalEmbedding (.inr v))).hom x) = 0
    rw [← hdiag]
    by_cases hz : b = 0
    · rw [hz, map_zero, smul_zero]
    · obtain ⟨k, hk⟩ := hfin v hz w'
      have hDegree : Module.finrank Fᵥ E𝓌 = m * k := hk
      let eval : (⨁ u : IdelePlace K.1, idelePlaceBrauerGroup u) →+
            galoisBrauerGroup Fᵥ (AlgebraicClosure Fᵥ) :=
        { toFun := fun z => z (.inr v)
          map_zero' := rfl
          map_add' _ _ := rfl }
      let f := inv.comp (eval.comp (absoluteBrauerDiagonal K))
      have hInv : m • inv b = 0 :=
        (map_nsmul f m x).symm.trans ((congrArg f hm).trans f.map_zero)
      calc
        Module.finrank Fᵥ E𝓌 • inv b = (m * k) • inv b := congrArg (· • inv b) hDegree
        _ = k • (m • inv b) := mul_nsmul (inv b) m k
        _ = 0 := (congrArg (k • ·) hInv).trans (nsmul_zero k)

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.brauerRes_eq_zero_of_dvd_localDegree
