import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.DyadicBaseConditions
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicRootDepth
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.DyadicCompositumSelmerBound
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicSelmerLengthInvariant
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicSelmerLocalData

/-! The bounded-degree dyadic base compares each real compositum's
Selmer length with a containing cyclotomic layer. -/

noncomputable section

open NumberField UpperTheory.V UpperTheory.V.Tower UpperTheory.V.Two UpperTheory.V.Kum
open UpperTheory.V.LDataCardLeFinrank WindowedLandauTheory.GaloisCohomology

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

namespace UpperTheory.V.Two

theorem twoBase (M : AbF) (q d : ℕ) [Fact q.Prime] [Fact d.Prime]
    (L : Type) [Field L] [NumberField L] (hL : IsAbField (base2 M q d) L) : Win.TwoBase M q d L := by
  obtain ⟨hmu, hdeg, hemb⟩ := dyadicBase_field_conditions M q d L hL
  refine ⟨by exact hmu, hdeg, hemb,
    fun e _ E _ _ hE => ?_⟩
  let Ω := AlgebraicClosure L
  letI : IsAlgClosure ℚ Ω :=
    ⟨IsAlgClosure.isAlgClosed L, Algebra.IsAlgebraic.trans ℚ L Ω⟩
  let i : E →ₐ[ℚ] Ω := IsAlgClosed.lift
  letI : Algebra E Ω := i.toRingHom.toAlgebra
  letI : IsScalarTower ℚ E Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : IsAlgClosure E Ω :=
    ⟨IsAlgClosure.isAlgClosed ℚ, Algebra.IsAlgebraic.tower_top (K := ℚ) E⟩
  let L₁ := Fn L Ω 2 (e + 2)
  letI : NumberField L₁ := inferInstanceAs (NumberField (Fn L Ω 2 (e + 2)))
  letI : IsAlgClosure L₁ Ω :=
    ⟨IsAlgClosure.isAlgClosed L, Algebra.IsAlgebraic.tower_top (K := L) L₁⟩
  obtain ⟨D⟩ := ldata_nonempty (F := E) (Ω := Ω) 2
  obtain ⟨D'⟩ := ldata_nonempty (F := L₁) (Ω := Ω) 2
  obtain ⟨m, hm, hLayer, hlen⟩ := dyadicCompositum_selmer_bound Ω M e q d L E hL hE D
  refine ⟨m, L₁, inferInstance, inferInstance, inferInstance, hLayer, hm, fun k _ => ?_⟩
  rw [← shaLen_eq_shaInv D, ← shaLen_eq_shaInv D']
  exact hlen D' k

end UpperTheory.V.Two

#print axioms UpperTheory.V.Two.twoBase
