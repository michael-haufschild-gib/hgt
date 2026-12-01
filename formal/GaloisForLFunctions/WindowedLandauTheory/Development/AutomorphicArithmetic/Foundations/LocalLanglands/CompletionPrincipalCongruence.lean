import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.PadicCongruenceTransport
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.PadicIntegralGroupTransport
import GaloisForLFunctions.HTGeometry.ABHN.NumberFieldFiniteLocalField

/-! The first principal congruence subgroup is compact and
is normalized by the integral general linear group. -/

noncomputable section

open NumberField IsDedekindDomain Matrix WithZero
open GlobalTheory.Reciprocity WindowedLandauTheory.UG WindowedLandauTheory.UG.P
open scoped ValuativeRel WithZero

namespace GlobalTheory.GLp

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
  {n : Type} [Fintype n] [DecidableEq n]

local notation "L" => HeightOneSpectrum.adicCompletion F v

private theorem compactSpace_completedIntegers : CompactSpace (CompletedIntegers v) := by
  obtain ⟨w, rfl⟩ := (FinitePlace.equivHeightOneSpectrum (K := F)).surjective v
  let J := w.maximalIdeal.adicCompletion F
  let ν : Valuation J ℤᵐ⁰ := Valued.v
  letI : ValuativeRel J := ValuativeRel.ofValuation ν
  letI : ν.Compatible := Valuation.Compatible.ofValuation ν
  letI : IsNonarchimedeanLocalField J :=
    GaloisForLFunctions.HTGeometry.ABHN.numberFieldAdicCompletionIsNonarchimedeanLocalField F w
  have hc := IsNonarchimedeanLocalField.isCompact_closedBall J 1
  have he : (ν.integer : Set J) = {x | ValuativeRel.valuation J x ≤ 1} := by
    ext x
    change ν x ≤ 1 ↔ ValuativeRel.valuation J x ≤ 1
    simpa only [map_one] using ValuativeRel.isEquiv ν (ValuativeRel.valuation J) x 1
  rw [← he] at hc
  exact isCompact_iff_compactSpace.mp hc

theorem isCompact_completionPrincipalCongruenceOne :
    IsCompact (completionPrincipalCongruenceOne v n : Set (GL n L)) := by
  let O := CompletedIntegers v
  let r := GeneralLinearGroup.map (n := n) (completionReduction v)
  letI : CompactSpace O := compactSpace_completedIntegers v
  letI : CompactSpace (Matrix n n O) := inferInstanceAs (CompactSpace (n → n → O))
  have hker : (r.ker : Set (GL n O)) =
      {g | ∀ i j, (Valued.v : Valuation L ℤᵐ⁰) ((g.val i j : L) - ((1 : Matrix n n O) i j : L)) < 1} := by
    ext g
    change r g = 1 ↔ _
    constructor
    · intro h i j
      apply (completionReduction_eq_iff v _ _).mp
      have he := congrArg (fun x : GL n (𝓞 F ⧸ v.asIdeal) => x.val i j) h
      change completionReduction v (g.val i j) = (1 : Matrix n n (𝓞 F ⧸ v.asIdeal)) i j at he
      exact he.trans (congrArg (fun M : Matrix n n (𝓞 F ⧸ v.asIdeal) => M i j)
        ((completionReduction v).mapMatrix.map_one)).symm
    · intro h
      apply Units.ext
      change (completionReduction v).mapMatrix g.val = 1
      rw [← (completionReduction v).mapMatrix.map_one]
      exact Matrix.ext fun i j => (completionReduction_eq_iff v _ _).mpr (h i j)
  have hball : IsOpen {x : L | (Valued.v : Valuation L ℤᵐ⁰) x < 1} := by
    simpa only [Valuation.restrict_lt_one_iff] using Valued.isOpen_ball L 1
  have hopen : IsOpen (r.ker : Set (GL n O)) := by
    rw [hker]
    simp only [Set.setOf_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => hball.preimage ?_
    exact (continuous_subtype_val.comp (Units.continuous_val.matrix_elem i j)).sub continuous_const
  have hι : Continuous (GeneralLinearGroup.map (n := n) (algebraMap O L)) :=
    Units.continuous_map (continuous_id.matrix_map continuous_subtype_val)
  exact (r.ker.isClosed_of_isOpen hopen).isCompact.image hι

theorem integral_conj_mem_completionPrincipalCongruenceOne
    {k g : GL n L} (hk : k ∈ GLint n (Ov F v)) (hg : g ∈ completionPrincipalCongruenceOne v n) :
    k⁻¹ * g * k ∈ completionPrincipalCongruenceOne v n := by
  let f := GeneralLinearGroup.map (n := n) (algebraMap (CompletedIntegers v) L)
  let r := GeneralLinearGroup.map (n := n) (completionReduction v)
  obtain ⟨u, hu, rfl⟩ := hg
  obtain ⟨b₀, hb⟩ := hk
  let b : GL n (CompletedIntegers v) := b₀
  have hb' : f b = k := hb
  change r u = 1 at hu
  refine ⟨b⁻¹ * u * b, ?_, ?_⟩
  · change r (b⁻¹ * u * b) = 1
    rw [map_mul, map_mul, map_inv, hu, mul_one, inv_mul_cancel]
  · change f (b⁻¹ * u * b) = k⁻¹ * f u * k
    rw [map_mul, map_mul, map_inv, hb']

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.isCompact_completionPrincipalCongruenceOne
