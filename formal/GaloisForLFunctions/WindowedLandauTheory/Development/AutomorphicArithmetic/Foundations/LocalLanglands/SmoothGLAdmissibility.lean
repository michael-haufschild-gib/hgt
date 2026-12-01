import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.OrderedMaximalJacquet
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.JacquetFiniteGeneration
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.JacquetLeviCuspidality
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothIrreducibleQuotient
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothInductionAdjunction
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothInductionFixedFinite

/-! A smooth irreducible representation embeds into induction from a
cuspidal quotient of a finest nonzero Jacquet module. Finiteness of
the inducing fixed spaces gives admissibility. -/

noncomputable section

open Matrix Representation
open scoped MonoidAlgebra

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GL (Fin n) K) V) [π.IsIrreducible]

private theorem finite_invariants_of_parabolic_embedding
    {m : ℕ} {d : Fin m → ℕ} (e : (Σ j : Fin m, Fin (d j)) ≃ Fin n)
    {W : Type} [AddCommGroup W] [Module ℂ W] [Nontrivial W]
    (σ : Representation ℂ (blockParabolic K (parabolicLabel d e)) W)
    (hπ : ∀ v : V, IsOpen {g : GL (Fin n) K | π g v = v})
    (f : IntertwiningMap (π.comp (blockParabolic K (parabolicLabel d e)).subtype) σ)
    (hf : Function.Surjective f)
    (had : ∀ J : Subgroup (blockParabolic K (parabolicLabel d e)), IsOpen (J : Set (blockParabolic K (parabolicLabel d e))) →
      FiniteDimensional ℂ (invariants (σ.comp J.subtype)))
    (H : Subgroup (GL (Fin n) K)) (hH : IsOpen (H : Set (GL (Fin n) K))) :
    FiniteDimensional ℂ (invariants (π.comp H.subtype)) := by
  let P := blockParabolic K (parabolicLabel d e)
  let τ : Representation ℂ (GL (Fin n) K) ((coind P.subtype σ).smoothVectors) :=
    smoothInduction P.subtype σ
  let E := smoothInductionHomEquiv P.subtype π σ hπ
  let F : IntertwiningMap (V := V) (W := ↥((coind P.subtype σ).smoothVectors)) π τ := E.symm f
  letI : AddCommGroup ↥((coind P.subtype σ).smoothVectors) :=
    Submodule.addCommGroup ((coind P.subtype σ).smoothVectors)
  have hF : Function.Injective F := by
    refine (IsIrreducible.injective_or_eq_zero (ρ := π) (σ := τ) F).resolve_right ?_
    intro hz
    have hfe : E F = f := E.apply_symm_apply f
    rw [hz] at hfe
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    obtain ⟨u, rfl⟩ := hf w
    apply hw
    rw [← hfe]
    rfl
  let I := localIntegralGL (n := Fin n) K
  have hEval (g : GL (Fin n) K) : IsOpen (inductionEvaluationSubgroup P.subtype H g : Set P) := by
    change IsOpen ((fun p : P => (MulAut.conj g⁻¹) p.val) ⁻¹' (H : Set (GL (Fin n) K)))
    exact hH.preimage (by
      simp only [MulAut.conj_apply, inv_inv]
      exact (continuous_const.mul continuous_subtype_val).mul continuous_const)
  letI : AddCommGroup ↥(smoothInductionFixed P.subtype σ H) :=
    Submodule.addCommGroup (smoothInductionFixed P.subtype σ H)
  letI : FiniteDimensional ℂ ↥(smoothInductionFixed P.subtype σ H) :=
    finiteDimensional_smoothInduction_fixed P.subtype σ I H (isCompact_localIntegralGL K) hH
      (exists_localParabolic_mul_integral K (parabolicLabel d e)) (fun g => had _ (hEval g))
  let Φ : ↥(invariants (π.comp H.subtype)) →ₗ[ℂ] ↥(smoothInductionFixed P.subtype σ H) :=
    (F.toLinearMap.comp (invariants (π.comp H.subtype)).subtype).codRestrict _ (fun u g => by
      have he := LinearMap.congr_fun (F.isIntertwining' g.val) u
      change F (π g.val u) = _ at he
      rw [show π g.val u = u from u.2 g] at he
      exact he.symm)
  exact FiniteDimensional.of_injective Φ fun u w h => Subtype.ext (hF (congrArg Subtype.val h))

theorem finite_invariants_of_irreducible_smooth
    (hπ : ∀ v : V, IsOpen {g : GL (Fin n) K | π g v = v})
    (H : Subgroup (GL (Fin n) K)) (hH : IsOpen (H : Set (GL (Fin n) K))) :
    FiniteDimensional ℂ (invariants (π.comp H.subtype)) := by
  letI : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GL (Fin n) K)) π.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨m, d, e, hnt, hzero⟩ := exists_ordered_maximalJacquet π
  let β := parabolicLabel d e
  let P := blockParabolic K β
  let τ := jacquetAction β π
  letI : Nontrivial (JacquetModule β π) := hnt
  letI : Module.Finite ℂ[P] τ.asModule :=
    finite_jacquetAction_of_cyclic β π (hπ v) (orbit_span_eq_top π hv)
  obtain ⟨Y, σ, q, hq, hirr, hσ⟩ :=
    exists_smooth_irreducible_quotient τ (isSmooth_jacquetAction β π hπ)
  letI := hirr
  have hcuspidal := smoothLeviCuspidal_of_jacquet_quotient e π σ q hq hσ hzero
  have had (J : Subgroup P) (hJ : IsOpen (J : Set P)) :
      FiniteDimensional ℂ (invariants (σ.comp J.subtype)) :=
    finite_invariants_of_levi_restriction e σ
      (jacquetQuotient_radical_trivial e π σ q hq) hcuspidal J hJ
  let f := q.comp (jacquetMap β π)
  have hf : Function.Surjective f := hq.comp (jacquetMap_surjective β π)
  letI : Nontrivial (JacquetModule β π ⧸ Y.toSubmodule) :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ P) σ.asModule
  exact finite_invariants_of_parabolic_embedding π e σ hπ f hf had H hH

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.finite_invariants_of_irreducible_smooth
