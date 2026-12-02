import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.CompletionResidueCardinality
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.RamificationAndResidueDegrees
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionTensorEquivalence

/-! The canonical valued extension of completions has the same
ramification index and residue degree as the corresponding primes. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain ValuativeRel GroundTheory.LocalField
open WindowedLandauTheory.ConjugateSelfDual GlobalTheory.CompanionTheory.LocalField
open scoped ValuativeRel WithZero GlobalTheory.Reciprocity.AdicLiesOver
open scoped GlobalTheory.CompanionTheory.LocalField

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]

scoped instance completionValuativeExtension :
    ValuativeExtension (v.adicCompletion K) (w.adicCompletion L) where
  vle_iff_vle a b := by
    change Valued.v (AdicLiesOver.completionMap v w a) ≤
      Valued.v (AdicLiesOver.completionMap v w b) ↔ Valued.v a ≤ Valued.v b
    rw [AdicLiesOver.valued_completionMap, AdicLiesOver.valued_completionMap]
    have hne : v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
      Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
    exact pow_le_pow_iff_left₀ zero_le zero_le hne

theorem residueDegree_adicCompletion :
    residueDegree (v.adicCompletion K) (w.adicCompletion L) = w.asIdeal.inertiaDeg (𝓞 K) := by
  letI := v.isMaximal
  letI := w.isMaximal
  have h := Ideal.cardQuot_pow_inertiaDeg (IsLocalRing.maximalIdeal 𝒪[v.adicCompletion K])
    (IsLocalRing.maximalIdeal 𝒪[w.adicCompletion L])
  change Nat.card 𝓀[v.adicCompletion K] ^
    residueDegree (v.adicCompletion K) (w.adicCompletion L) = Nat.card 𝓀[w.adicCompletion L] at h
  have hsmall : 2 ≤ Nat.card 𝓀[v.adicCompletion K] := by
    letI : Fintype 𝓀[v.adicCompletion K] := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  apply Nat.pow_right_injective hsmall
  change Nat.card 𝓀[v.adicCompletion K] ^ residueDegree (v.adicCompletion K) (w.adicCompletion L) =
    Nat.card 𝓀[v.adicCompletion K] ^ w.asIdeal.inertiaDeg (𝓞 K)
  rw [h, completion_residue_card, completion_residue_card]
  exact (Ideal.cardQuot_pow_inertiaDeg v.asIdeal w.asIdeal).symm

theorem ramificationIndex_adicCompletion :
    ramificationIndex (v.adicCompletion K) (w.adicCompletion L) =
      w.asIdeal.ramificationIdx (𝓞 K) := by
  have he := ramificationIndex_mul_residueDegree (v.adicCompletion K) (w.adicCompletion L)
  rw [finiteCompletion_finrank_eq_ramification_mul_inertia L v w, ← residueDegree_adicCompletion v w] at he
  exact Nat.eq_of_mul_eq_mul_right (residueDegree_pos (v.adicCompletion K) (w.adicCompletion L)) he

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.ramificationIndex_adicCompletion
