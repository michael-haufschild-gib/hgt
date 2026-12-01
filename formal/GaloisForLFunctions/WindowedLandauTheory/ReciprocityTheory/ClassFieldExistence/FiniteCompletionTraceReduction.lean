import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionNormReduction
import Mathlib.RingTheory.Trace.Basic

/-! Trace on completed integers reduces to residue-field trace at an
unramified prime. A lift of a residue element with nonzero trace then
has unit trace and unit norm. -/

noncomputable section

open NumberField IsDedekindDomain
open scoped GlobalTheory.Reciprocity.AdicLiesOver Pointwise

namespace GlobalTheory.Reciprocity

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal]

local notation "D" => MulAction.stabilizer Gal(L/K) w.asIdeal

private theorem algebraMap_trace_eq_sum_decomposition (x : w.adicCompletion L) :
    algebraMap (v.adicCompletion K) (w.adicCompletion L) (Algebra.trace (v.adicCompletion K) _ x) =
      ∑ σ : D, decompositionMulEquiv v w σ x := by
  rw [trace_eq_sum_automorphisms]
  exact Fintype.sum_equiv (decompositionMulEquiv v w).symm.toEquiv _ _ fun σ => by
    change σ x = decompositionMulEquiv v w ((decompositionMulEquiv v w).symm σ) x
    rw [MulEquiv.apply_symm_apply]

def completedIntegerTrace (x : CompletedIntegers w) : CompletedIntegers v :=
  ⟨Algebra.trace (v.adicCompletion K) (w.adicCompletion L) x.val, by
    have h : algebraMap (v.adicCompletion K) (w.adicCompletion L)
        (Algebra.trace (v.adicCompletion K) (w.adicCompletion L) x.val) ∈ CompletedIntegers w := by
      rw [algebraMap_trace_eq_sum_decomposition v w]
      exact Subring.sum_mem _ fun σ _ => (decompositionOnCompletedIntegers v w σ x).2
    change Valued.v (AdicLiesOver.completionMap v w _) ≤ 1 at h
    rw [AdicLiesOver.valued_completionMap] at h
    exact (pow_le_one_iff_of_nonneg zero_le (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver
      w.asIdeal v.ne_bot)).mp h⟩

private theorem completedIntegerTrace_sum_decomposition (x : CompletedIntegers w) :
    completedIntegerAlgebraMap v w (completedIntegerTrace v w x) =
      ∑ σ : D, decompositionOnCompletedIntegers v w σ x := by
  apply Subtype.ext
  change algebraMap (v.adicCompletion K) (w.adicCompletion L)
      (Algebra.trace (v.adicCompletion K) (w.adicCompletion L) x.val) =
    (CompletedIntegers w).subtype (∑ σ : D, decompositionOnCompletedIntegers v w σ x)
  rw [map_sum]
  exact algebraMap_trace_eq_sum_decomposition v w x.val

theorem completionReduction_trace_of_unramified (he : w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (x : CompletedIntegers w) :
    completionReduction v (completedIntegerTrace v w x) =
      Algebra.trace (𝓞 K ⧸ v.asIdeal) (𝓞 L ⧸ w.asIdeal) (completionReduction w x) := by
  letI := v.isMaximal
  letI := w.isMaximal
  letI := Ideal.Quotient.field v.asIdeal
  letI := Ideal.Quotient.field w.asIdeal
  letI : Finite (𝓞 L ⧸ w.asIdeal) := w.asIdeal.finiteQuotientOfFreeOfNeBot w.ne_bot
  apply (algebraMap (𝓞 K ⧸ v.asIdeal) (𝓞 L ⧸ w.asIdeal)).injective
  rw [← completionReduction_algebraMap v w, completedIntegerTrace_sum_decomposition,
    map_sum, trace_eq_sum_automorphisms]
  exact Fintype.sum_bijective _ (quotientStabilizerHom_bijective v w he) _ _
    (fun σ => completionReduction_decomposition v w σ x)

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.completionReduction_trace_of_unramified
