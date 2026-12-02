import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerBaseChangeSquare
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerLocalEmbeddingIndependence

/-! A common algebraic closure compares local restrictions before and
after a finite change of base. -/

namespace GroundTheory.ProfCoh

open CategoryTheory

variable {K E F F' L : Type} [Field K] [Field E] [Field F] [Field F'] [Field L]
  [Algebra K E] [Algebra K F] [Algebra K F'] [Algebra E F'] [Algebra F F']
  [IsScalarTower K E F'] [IsScalarTower K F F']
  [Algebra K L] [Algebra E L] [IsScalarTower K E L]
  [IsGalois K L] [IsGalois E L] [CharZero F] [CharZero F']

local notation "Ω" => AlgebraicClosure F
local notation "Ω'" => AlgebraicClosure F'

theorem brauerRes_local_eq_zero_of (c : F' →ₐ[F] Ω)
    (e : L →ₐ[K] Ω) (e' : L →ₐ[E] Ω') (x : galoisBrauerGroup K L)
    (h : letI : Algebra F' Ω := c.toRingHom.toAlgebra
      ∀ [IsScalarTower F F' Ω] [IsAlgClosure F' Ω],
        (brauerRes F F' Ω).hom ((brauerMapAlong K F L Ω e).hom x) = 0) :
    (brauerMapAlong E F' L Ω' e').hom ((brauerRes K E L).hom x) = 0 := by
  letI : Algebra F' Ω := c.toRingHom.toAlgebra
  letI : IsScalarTower F F' Ω := .of_algebraMap_eq fun a => (c.commutes a).symm
  letI : IsScalarTower K F' Ω :=
    .of_algebraMap_eq fun a => ((c.restrictScalars K).commutes a).symm
  letI : Algebra E Ω := (c.toRingHom.comp (algebraMap E F')).toAlgebra
  letI : IsScalarTower E F' Ω := .of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower K E Ω := .of_algebraMap_eq fun a => by
    change algebraMap K Ω a = c (algebraMap E F' (algebraMap K E a))
    rw [← IsScalarTower.algebraMap_apply K E F']
    exact ((c.restrictScalars K).commutes a).symm
  letI : IsAlgClosure F' Ω :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) F'⟩
  let θ : Ω' ≃ₐ[F'] Ω := IsAlgClosure.equiv F' Ω' Ω
  let q : L →ₐ[E] Ω := (θ.toAlgHom.restrictScalars E).comp e'
  let b := brauerMapAlong F' F' Ω' Ω θ.toAlgHom
  haveI : IsIso b := isIso_brauerMapAlong_of_bijective θ.toAlgHom θ.bijective
  have hcomp : brauerMapAlong E F' L Ω q = brauerMapAlong E F' L Ω' e' ≫ b :=
    brauerMapAlong_comp (J := F') e' θ.toAlgHom
  have he : brauerMapAlong K F L Ω (q.restrictScalars K) = brauerMapAlong K F L Ω e :=
    brauerMapAlong_eq_of_embeddings _ _
  have hs := brauerRes_comp_brauerMapAlong (K := K) (F := F) (F' := F') q
  rw [hcomp, he, ← Category.assoc] at hs
  have hz := congrArg (fun m : galoisBrauerGroup K L ⟶ galoisBrauerGroup F' Ω => m.hom x) hs
  apply (ModuleCat.mono_iff_injective b).1 inferInstance
  have hz' : (brauerRes F F' Ω).hom ((brauerMapAlong K F L Ω e).hom x) = 0 := h
  exact hz.trans (hz'.trans (map_zero b.hom).symm)

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.brauerRes_local_eq_zero_of
