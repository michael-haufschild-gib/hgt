import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.DyadicCompositumLayer
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.DyadicSelmerFieldRestriction

/-! A real compositum at the dyadic stage embeds in a cyclotomic
layer of the bounded-degree base. The Selmer length increases by at
most one when bounded through that layer. -/

noncomputable section

open NumberField WindowedLandauTheory.GaloisCohomology UpperTheory.V.Kum

namespace UpperTheory.V.Two

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem layer_isAlgClosure
    {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
    (K : IntermediateField L Ω) : IsAlgClosure K Ω :=
  ⟨IsAlgClosure.isAlgClosed L, Algebra.IsAlgebraic.tower_top (K := L) K⟩

theorem dyadicCompositum_selmer_bound
    (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    (M : AbF) (e q d : ℕ) [Fact q.Prime] [Fact d.Prime]
    (L E : Type) [Field L] [NumberField L] [Algebra L Ω]
    [Field E] [NumberField E] [Algebra E Ω] [IsAlgClosure E Ω]
    (hL : IsAbField (base2 M q d) L) (hE : IsCompField M e q d E) (D : LData E Ω 2) :
    letI : IsScalarTower ℚ L Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    letI : IsAlgClosure L Ω :=
      ⟨IsAlgClosure.isAlgClosed ℚ, Algebra.IsAlgebraic.tower_top (K := ℚ) L⟩
    let L₁ := Fn L Ω 2 (e + 2)
    letI : IsAlgClosure L₁ Ω := layer_isAlgClosure L₁
    ∃ m ≤ e + 2, IsLayer 2 m L L₁ ∧
      ∀ (D' : LData L₁ Ω 2) (k : ℤ), shaLen D k ≤ 1 + shaLen D' k := by
  intro L₁
  letI : IsScalarTower ℚ L Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : IsAlgClosure L Ω :=
    ⟨IsAlgClosure.isAlgClosed ℚ, Algebra.IsAlgebraic.tower_top (K := ℚ) L⟩
  letI : NumberField L₁ := inferInstanceAs (NumberField (Fn L Ω 2 (e + 2)))
  letI : IsAlgClosure L₁ Ω := layer_isAlgClosure L₁
  obtain ⟨⟨m, hm, hLayer⟩, hle, hidx⟩ :=
    dyadicCompositum_cyclotomicLayer Ω M e q d L E hL hE
  refine ⟨m, hm, hLayer, fun D' k => ?_⟩
  rw [add_comm 1]
  exact shaLen_le_add_one_of_galOf_index_two D D' k hle hidx

end UpperTheory.V.Two

#print axioms UpperTheory.V.Two.dyadicCompositum_selmer_bound
