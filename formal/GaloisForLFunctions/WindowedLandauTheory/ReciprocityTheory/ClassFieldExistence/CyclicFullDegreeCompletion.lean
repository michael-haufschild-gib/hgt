import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.FiniteDegreeOneFrobenius
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionDecompositionGroup

/-! A Frobenius generator gives a full-degree completion of a cyclic
number-field extension. -/

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain
open scoped Pointwise GlobalTheory.Reciprocity.AdicLiesOver

theorem exists_full_degree_completion_of_isCyclic (K L : Type) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)]
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite) :
    ∃ v : HeightOneSpectrum (𝓞 K), v ∉ S ∧ ∀ (w : HeightOneSpectrum (𝓞 L))
      [w.asIdeal.LiesOver v.asIdeal],
        Module.finrank (v.adicCompletion K) (w.adicCompletion L) = Module.finrank K L := by
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  obtain ⟨v, hv, -, P, hP, hPv, hFrob⟩ :=
    DegreeOneFrobenius.exists_arithmeticFrobenius_away K L σ S hS
  letI := hP
  letI := hPv
  letI := v.isMaximal
  letI : Finite (𝓞 K ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  letI : Finite v.asIdeal.ResidueField :=
    Finite.of_surjective _ v.asIdeal.bijective_algebraMap_quotient_residueField.surjective
  have htop : MulAction.stabilizer Gal(L/K) P = ⊤ :=
    eq_top_iff.2 fun g _ => Subgroup.zpowers_le_of_mem hFrob.mem_stabilizer (hσ g)
  have hcard : Nat.card (MulAction.stabilizer Gal(L/K) P) = Module.finrank K L := by
    rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, IsGalois.card_aut_eq_finrank]
  refine ⟨v, hv, fun w _ => ?_⟩
  letI := isGalois_adicCompletion v w
  calc
    Module.finrank (v.adicCompletion K) (w.adicCompletion L) =
        Nat.card Gal(w.adicCompletion L/v.adicCompletion K) :=
      (IsGalois.card_aut_eq_finrank _ _).symm
    _ = Nat.card (MulAction.stabilizer Gal(L/K) w.asIdeal) :=
      (Nat.card_congr (decompositionMulEquiv v w).toEquiv).symm
    _ = Nat.card (MulAction.stabilizer Gal(L/K) P) := by
      rw [Ideal.card_stabilizer_eq v.asIdeal w.asIdeal, Ideal.card_stabilizer_eq v.asIdeal P]
    _ = Module.finrank K L := hcard

end GlobalTheory.Reciprocity


