import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.CyclicNormPrefixProducts
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Data.ZMod.Basic

/-! The fixed field of an open cyclic character has norm given by the corresponding Frobenius orbit. -/

noncomputable section

open IntermediateField

namespace GlobalTheory.CompanionTheory.KummerNorm

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  {N : ℕ} [NeZero N] (ψ : Gal(Ω/K) →* Multiplicative (ZMod N))
  (hopen : IsOpen (ψ.ker : Set Gal(Ω/K)))

omit [NeZero N] in
include hopen in
theorem fixingSubgroup_fixedField_char : (fixedField ψ.ker).fixingSubgroup = ψ.ker :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨ψ.ker, Subgroup.isClosed_of_isOpen _ hopen⟩

omit [NeZero N] in
include hopen in
theorem finiteDimensional_charField : FiniteDimensional K (fixedField ψ.ker) := by
  apply (InfiniteGalois.isOpen_iff_finite (fixedField ψ.ker)).mp
  rw [fixingSubgroup_fixedField_char ψ hopen]
  exact hopen

/-- Restriction identifies the cyclic character quotient with the Galois group of its fixed field. -/
def charFieldEquiv (hψ : Function.Surjective ψ) :
    Multiplicative (ZMod N) ≃* Gal(fixedField ψ.ker/K) :=
  (QuotientGroup.quotientKerEquivOfSurjective ψ hψ).symm.trans
    (InfiniteGalois.normalAutEquivQuotient ⟨ψ.ker, Subgroup.isClosed_of_isOpen _ hopen⟩)

omit [NeZero N] in
theorem charFieldEquiv_apply (hψ : Function.Surjective ψ) (g : Gal(Ω/K)) :
    charFieldEquiv ψ hopen hψ (ψ g) = AlgEquiv.restrictNormalHom (fixedField ψ.ker) g := by
  let e := QuotientGroup.quotientKerEquivOfSurjective ψ hψ
  change InfiniteGalois.normalAutEquivQuotient
    ⟨ψ.ker, Subgroup.isClosed_of_isOpen _ hopen⟩ (e.symm (e (QuotientGroup.mk g))) = _
  rw [e.symm_apply_apply]
  rfl

omit [IsGalois K Ω] [NeZero N] in
@[simp] theorem char_pow_apply {σ : Gal(Ω/K)} (hσ : ψ σ = Multiplicative.ofAdd 1) (i : ℕ) :
    ψ (σ ^ i) = Multiplicative.ofAdd (i : ZMod N) := by
  apply Multiplicative.toAdd.injective
  rw [map_pow, hσ, toAdd_pow]
  simp

include hopen in
theorem charField_smul_agrees (hψ : Function.Surjective ψ)
    {σ : Gal(Ω/K)} (hσ : ψ σ = Multiplicative.ofAdd 1) (g : Gal(Ω/K))
    (x : fixedField ψ.ker) :
    g (x : Ω) = (σ ^ (Multiplicative.toAdd (ψ g)).val) (x : Ω) := by
  have h : ψ (σ ^ (Multiplicative.toAdd (ψ g)).val) = ψ g := by
    rw [char_pow_apply ψ hσ]
    simp
  have he := congrArg (charFieldEquiv ψ hopen hψ) h.symm
  rw [charFieldEquiv_apply, charFieldEquiv_apply] at he
  have hx := congrArg (fun t : Gal(fixedField ψ.ker/K) => (t x : Ω)) he
  simpa only [AlgEquiv.restrictNormalHom_apply] using hx

omit [NeZero N] in
theorem action_pow_charField (g : Gal(Ω/K)) (x : fixedField ψ.ker) :
    g (x : Ω) ∈ fixedField ψ.ker := by
  rw [← AlgEquiv.restrictNormalHom_apply (fixedField ψ.ker)]
  exact ((AlgEquiv.restrictNormalHom (fixedField ψ.ker) g) x).2

private def finZModEquiv (N : ℕ) [NeZero N] : Fin N ≃ ZMod N where
  toFun i := (i.val : ZMod N)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv z := by simp

private def charFieldEnumerate (hψ : Function.Surjective ψ) : Fin N ≃ Gal(fixedField ψ.ker/K) :=
  ((finZModEquiv N).trans Multiplicative.ofAdd).trans (charFieldEquiv ψ hopen hψ).toEquiv

include hopen in
private theorem charFieldEnumerate_apply {σ : Gal(Ω/K)} (hσ : ψ σ = Multiplicative.ofAdd 1)
    (hψ : Function.Surjective ψ) (i : Fin N) :
    charFieldEnumerate ψ hopen hψ i = AlgEquiv.restrictNormalHom (fixedField ψ.ker) (σ ^ (i : ℕ)) := by
  change charFieldEquiv ψ hopen hψ (Multiplicative.ofAdd (i.val : ZMod N)) = _
  rw [← char_pow_apply ψ hσ, charFieldEquiv_apply]

include hopen in
theorem finrank_charField (hψ : Function.Surjective ψ) : Module.finrank K (fixedField ψ.ker) = N := by
  letI := finiteDimensional_charField ψ hopen
  rw [← IsGalois.card_aut_eq_finrank, ← Nat.card_congr (charFieldEnumerate ψ hopen hψ)]
  exact Nat.card_fin N

include hopen in
theorem normPrefix_eq_norm {σ : Gal(Ω/K)} (hσ : ψ σ = Multiplicative.ofAdd 1)
    (hψ : Function.Surjective ψ) (v : (fixedField ψ.ker)ˣ) :
    ((normPrefix σ (Units.map (algebraMap (fixedField ψ.ker) Ω : fixedField ψ.ker →* Ω) v) N : Ωˣ) : Ω) =
      algebraMap K Ω (Algebra.norm K (v : fixedField ψ.ker)) := by
  classical
  letI := finiteDimensional_charField ψ hopen
  let e := charFieldEnumerate ψ hopen hψ
  calc
    _ = ∏ i : Fin N, (σ ^ (i : ℕ)) ((v : fixedField ψ.ker) : Ω) := by
      change Units.coeHom Ω (normPrefix σ _ N) = _
      rw [normPrefix, map_prod]
      change (∏ j ∈ Finset.range N, (σ ^ j) ((v : fixedField ψ.ker) : Ω)) = _
      exact (Fin.prod_univ_eq_prod_range (fun j => (σ ^ j) ((v : fixedField ψ.ker) : Ω)) N).symm
    _ = ∏ a : Gal(fixedField ψ.ker/K), ((a (v : fixedField ψ.ker)) : Ω) := by
      rw [← e.prod_comp]
      refine Finset.prod_congr rfl fun i _ => ?_
      change _ = (charFieldEnumerate ψ hopen hψ i (v : fixedField ψ.ker) : Ω)
      rw [charFieldEnumerate_apply ψ hopen hσ hψ, AlgEquiv.restrictNormalHom_apply]
    _ = _ := by
      change (∏ a : Gal(fixedField ψ.ker/K), algebraMap (fixedField ψ.ker) Ω (a (v : fixedField ψ.ker))) = _
      rw [IsScalarTower.algebraMap_apply K (fixedField ψ.ker) Ω, Algebra.norm_eq_prod_automorphisms,
        map_prod]

end GlobalTheory.CompanionTheory.KummerNorm

end

#print axioms GlobalTheory.CompanionTheory.KummerNorm.normPrefix_eq_norm
