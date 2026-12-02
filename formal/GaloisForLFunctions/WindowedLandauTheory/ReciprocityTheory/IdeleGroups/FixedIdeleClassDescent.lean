import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.SemilocalFixedUnitDescent
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IdelesFromLocalUnits
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.LocalUnitFiltration

/-! Galois-fixed ideles and idele classes come from the base field.
Integral local units descend outside the finite exceptional set, and
Hilbert 90 lifts a fixed class to a fixed idele. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain GroundTheory.ProfCoh IdeleGroup Filter WithZero
open scoped NumberField.LiesOver GlobalTheory.Reciprocity.AdicLiesOver

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

private theorem integralUnit_of_integralUnit_completionMap
    (v : HeightOneSpectrum (𝓞 K)) (u : finitePlacesAbove L v) (a : (v.adicCompletion K)ˣ)
    (h : Units.map (AdicLiesOver.completionMap v u.val) a ∈
      (Submonoid.ofClass (u.val.adicCompletionIntegers L)).units) :
    a ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units := by
  rw [← unitsLevel_zero, mem_unitsLevel] at h ⊢
  have hpow : Valued.v (a : v.adicCompletion K) ^ v.asIdeal.ramificationIdx' u.val.asIdeal = 1 := by
    exact (AdicLiesOver.valued_completionMap v u.val (a : v.adicCompletion K)).symm.trans h.1
  have hn : v.asIdeal.ramificationIdx' u.val.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver u.val.asIdeal v.ne_bot
  have hval : Valued.v (a : v.adicCompletion K) = 1 :=
    (show StrictMono (fun g : ℤᵐ⁰ => g ^ v.asIdeal.ramificationIdx' u.val.asIdeal) from
      fun _ _ hg => pow_lt_pow_left₀ hg zero_le hn).injective (hpow.trans (one_pow _).symm)
  exact ⟨hval, by simpa only [Nat.cast_zero, neg_zero, exp_zero] using
    Valuation.map_sub_le _ hval.le (show Valued.v (1 : v.adicCompletion K) ≤ 1 by simp)⟩

theorem exists_idele_extension_of_fixed (x : IdeleGroup L) (hx : ∀ σ : Gal(L/K), σ • x = x) :
    ∃ y : IdeleGroup K, extension K L y = x := by
  choose a ha using fun v : HeightOneSpectrum (𝓞 K) =>
    exists_finiteUnit_of_fixed v (finiteProjAbove v x) (fun σ => by
      rw [← finiteProjAbove_smul v σ x, hx σ])
  choose b hb using fun v : InfinitePlace K =>
    exists_infiniteUnit_of_fixed v (infiniteProjAbove v x) (fun σ => by
      rw [← infiniteProjAbove_smul v σ x, hx σ])
  have hint : ∀ᶠ v in cofinite, a v ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units :=
    (eventually_forall_finitePlacesAbove (K := K) (eventually_finiteProj_integralUnits x)).mono
      fun v hv => by
        obtain ⟨u⟩ := nonempty_finitePlacesAbove (L := L) v
        apply integralUnit_of_integralUnit_completionMap v u
        rw [ha v u]
        exact hv u
  let y := ofLocalUnits ⟨a, hint⟩ b
  refine ⟨y, ext_of_localUnits ?_ ?_⟩
  · intro w
    let v := w.under (𝓞 K)
    letI : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
    let u : finitePlacesAbove L v := ⟨w, (mem_finitePlacesAbove L v w).mpr inferInstance⟩
    apply Units.ext
    change AdicLiesOver.completionMap v w (finiteProj v y : v.adicCompletion K) = finiteProj w x
    rw [show finiteProj v y = a v from finiteProj_ofLocalUnits _ _ v]
    exact congrArg Units.val (ha v u)
  · intro w
    let v := w.comap (algebraMap K L)
    letI : w.1.LiesOver v.1 := ⟨rfl⟩
    let u : infinitePlacesAbove L v := ⟨w, (mem_infinitePlacesAbove L v w).mpr inferInstance⟩
    apply Units.ext
    change algebraMap v.Completion w.Completion (infiniteProj v y : v.Completion) = infiniteProj w x
    rw [show infiniteProj v y = b v from infiniteProj_ofLocalUnits _ _ v]
    exact congrArg Units.val (hb v u)

theorem exists_ideleClass_extension_of_fixed (c : IdeleClassGroup L)
    (hc : ∀ σ : Gal(L/K), σ • c = c) :
    ∃ a : IdeleClassGroup K, IdeleClassGroup.extension K L a = c := by
  obtain ⟨x, hx, rfl⟩ := exists_fixed_idele_of_fixed_class K L c hc
  obtain ⟨y, rfl⟩ := exists_idele_extension_of_fixed x hx
  exact ⟨IdeleClassGroup.mk K y, IdeleClassGroup.extension_mk K L y⟩

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.exists_idele_extension_of_fixed
#print axioms GlobalTheory.Reciprocity.exists_ideleClass_extension_of_fixed
