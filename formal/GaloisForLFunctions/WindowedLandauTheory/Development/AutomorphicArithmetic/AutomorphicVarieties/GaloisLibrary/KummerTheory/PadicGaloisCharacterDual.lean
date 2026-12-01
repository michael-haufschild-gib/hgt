import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.UnramifiedAdditiveCharacters
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.PadicPrimaryTorsionDual

/-! The discrete p-adic quotient character module of a closed Galois
subgroup is primary torsion. Its p-torsion embeds into the prime
character module, and a rank bound generates its linear dual. -/

noncomputable section

open NumberField WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal
open WindowedLandauTheory.GaloisCohomology

namespace UpperTheory.V.Kum

theorem xDual_padicQuotient_dual_generated
    (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (l : ℕ) [Fact l.Prime] (N rk : ℕ) (H : Subgroup (G F Ω)) (hC : IsClosed (H : Set (G F Ω)))
    (hrk : Finite (XDual N H (ZMod l) (ZMod l)) ∧ Nat.card (XDual N H (ZMod l) (ZMod l)) ≤ l ^ rk) :
    let D := XDual N H ℤ_[l] (QZ l)
    ∃ f : (Fin rk → ℤ_[l]) →ₗ[ℤ_[l]] (D →ₗ[ℤ_[l]] QZ l), Function.Surjective f := by
  classical
  intro D
  letI : Finite (XDual N H (ZMod l) (ZMod l)) := hrk.1
  haveI : CompactSpace H := isCompact_iff_compactSpace.mp hC.isCompact
  have htors : ∀ φ : D, ∃ k : ℕ, (l : ℤ_[l]) ^ k • φ = 0 := by
    intro φ
    have hfin := IsLocallyConstant.range_finite φ.2.1
    have hQ (x : QZ l) : ∃ k : ℕ, (l : ℤ_[l]) ^ k • x = 0 := by
      obtain ⟨k, hk⟩ := (qzBasic l).2.1 x
      exact ⟨k, by rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]; exact hk⟩
    choose r hr using hQ
    refine ⟨∑ q ∈ hfin.toFinset, r q, ?_⟩
    apply Subtype.ext
    funext u
    have hq : (φ : H → QZ l) u ∈ hfin.toFinset := by simp
    change (l : ℤ_[l]) ^ (∑ q ∈ hfin.toFinset, r q) • (φ : H → QZ l) u = 0
    rw [← Finset.add_sum_erase _ _ hq, pow_add, mul_comm, mul_smul, hr, smul_zero]
  obtain ⟨ι, hι, hιr, -⟩ := zmodToQZ l 1
  let κ : ZMod l →+ QZ l := ι.comp (ZMod.ringEquivCongr (pow_one l).symm).toAddMonoidHom
  have hκ : Function.Injective κ := hι.comp (ZMod.ringEquivCongr (pow_one l).symm).injective
  have hκr : ∀ q : QZ l, (l : ℤ_[l]) • q = 0 → κ (Function.invFun κ q) = q := by
    intro q hq
    apply Function.invFun_eq
    obtain ⟨a, ha⟩ := (hιr q).2 (by rw [pow_one]; exact hq)
    exact ⟨(ZMod.ringEquivCongr (pow_one l).symm).symm a, by simp [κ, ha]⟩
  have hval : ∀ φ : Submodule.torsionBy ℤ_[l] (D) (l : ℤ_[l]), ∀ u : H,
      (l : ℤ_[l]) • ((φ : D) : H → QZ l) u = 0 := by
    intro φ u
    have h := (Submodule.mem_torsionBy_iff _ _).1 φ.2
    have h2 := congrArg (fun ψ : D => (ψ : H → QZ l) u) h
    exact h2
  let f : Submodule.torsionBy ℤ_[l] (D) (l : ℤ_[l]) → XDual N H (ZMod l) (ZMod l) :=
    fun φ => ⟨fun u => Function.invFun κ (((φ : D) : H → QZ l) u), by
      have hφ := (φ : D).2
      refine ⟨by exact hφ.1.comp (Function.invFun κ), ?_, ?_, ?_⟩
      · intro a b
        apply hκ
        rw [map_add, hκr _ (hval φ _), hκr _ (hval φ _), hκr _ (hval φ _), hφ.2.1]
      · intro A u hu
        apply hκ
        rw [hκr _ (hval φ _), hφ.2.2.1 A u hu, map_zero]
      · intro A hA u hu
        apply hκ
        rw [hκr _ (hval φ _), hφ.2.2.2 A hA u hu, map_zero]⟩
  have hf : Function.Injective f := by
    intro φ ψ h
    apply Subtype.ext
    apply Subtype.ext
    funext u
    have h1 := congrArg (fun χ : XDual N H (ZMod l) (ZMod l) => κ ((χ : H → ZMod l) u)) h
    simp only [f] at h1
    rwa [hκr _ (hval φ u), hκr _ (hval ψ u)] at h1
  exact primary_torsion_dual_generated l D rk htors ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans hrk.2⟩

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.xDual_padicQuotient_dual_generated
