import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.CohomologyRestrictionFunction
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicSelmerFixingSubgroup
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicTwistedCharacters

/-! Restricting an absolute Selmer cocycle to the infinite
cyclotomic fixing group gives an invariant locally constant character
with the same inertia and decomposition conditions. -/

noncomputable section

open NumberField IsDedekindDomain ReciprocityTheory.Gal
open WindowedLandauTheory.ConjugateSelfDual WindowedLandauTheory.GaloisCohomology
open UpperTheory.V.LDataCardLeFinrank

namespace UpperTheory.V.Kum

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (l : ℕ) [Fact l.Prime] (e : ℤ)

local notation "H" => MonoidHom.ker (cycZ F Ω l)
local notation "ρ" => absoluteQzTwist F Ω l e
local notation "S" => absoluteSelmer ρ (Above F l)
local notation "D" => cyclotomicCharacterModule (F := F) (Ω := Ω) l l
local notation "T" => cyclotomicCharacterTwist (F := F) (Ω := Ω) l l e

theorem absoluteQzTwist_eq_one_on_cyclotomicKernel (g : G F Ω) (hg : g ∈ H) :
    ρ g = 1 := by
  apply LinearMap.ext
  intro x
  change ((cycZ F Ω l g ^ (-e) : ℤ_[l]ˣ) : ℤ_[l]) • x = x
  rw [MonoidHom.mem_ker.mp hg, one_zpow, Units.val_one, one_smul]

private theorem selmer_cocycle_vanishes_on_local_intersection (z : Z1 ρ)
    (hz : (Submodule.Quotient.mk z : H1 ρ) ∈ S)
    (A : ValuationSubring Ω) (u : H) (hu : u.val ∈ valuationSelmerSubgroup F l A) :
    z.val u.val = 0 := by
  rw [absoluteSelmer_eq_valuationSelmer l] at hz
  have h := (Submodule.mem_iInf _).mp hz A
  have h' := (resH1_mk_eq_zero_iff ρ _ z).mp (LinearMap.mem_ker.mp h)
  obtain ⟨m, hm⟩ := h'
  have he := hm ⟨u.val, hu⟩
  change z.val u.val = ρ u.val m - m at he
  rwa [absoluteQzTwist_eq_one_on_cyclotomicKernel l e _ u.property, Module.End.one_apply, sub_self] at he

private theorem restrict_selmer_cocycle (z : Z1 ρ)
    (hz : (Submodule.Quotient.mk z : H1 ρ) ∈ S) :
    ∃ χ : D, χ.val = z.val ∘ Subtype.val ∧ χ ∈ (T).invariants := by
  let f : H → QZ l := z.val ∘ Subtype.val
  have htriv (u : H) : ρ u.val = 1 :=
    absoluteQzTwist_eq_one_on_cyclotomicKernel l e _ u.property
  have hf : f ∈ XDual l H ℤ_[l] (QZ l) := by
    refine ⟨(IsLocallyConstant.iff_continuous f).2
      (z.property.1.comp continuous_subtype_val), ?_, ?_, ?_⟩
    · intro u v
      change z.val (u.val * v.val) = z.val u.val + z.val v.val
      rw [z.property.2, htriv, Module.End.one_apply]
    · intro A u hu
      apply selmer_cocycle_vanishes_on_local_intersection l e z hz A u
      unfold valuationSelmerSubgroup
      split_ifs
      · exact Ine_le_Dec A hu
      · exact hu
    · intro A hA u hu
      apply selmer_cocycle_vanishes_on_local_intersection l e z hz A u
      simpa only [valuationSelmerSubgroup, if_pos hA] using hu
  let χ : D := ⟨f, hf⟩
  refine ⟨χ, rfl, ?_⟩
  rw [Representation.mem_invariants]
  intro g
  apply Subtype.ext
  funext u
  let v := characterConjugation H g u
  change ρ g (z.val v.val) = z.val u.val
  have he : u.val * g = g * v.val := by
    change u.val * g = g * (characterConjugation H g u).val
    rw [characterConjugation_val, ← mul_assoc, mul_inv_cancel_left]
  have h₁ := z.property.2 u.val g
  have h₂ := z.property.2 g v.val
  rw [he, h₂, htriv u, Module.End.one_apply, add_comm (z.val u.val)] at h₁
  exact add_left_cancel h₁

def cyclotomicSelmerCharacterMap : S →ₗ[ℤ_[l]] (T).invariants := by
  let f := h1RestrictionFunction ρ H (absoluteQzTwist_eq_one_on_cyclotomicKernel l e)
  let g : S →ₗ[ℤ_[l]] D := (f.comp (S).subtype).codRestrict D (by
    intro x
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ x.val
    obtain ⟨χ, he, -⟩ := restrict_selmer_cocycle l e z (hz.symm ▸ x.property)
    change f x.val ∈ D
    rw [← hz]
    change z.val ∘ Subtype.val ∈ D
    rw [← he]
    exact χ.property)
  refine g.codRestrict (T).invariants ?_
  intro x
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ x.val
  obtain ⟨χ, he, hχ⟩ := restrict_selmer_cocycle l e z (hz.symm ▸ x.property)
  have heq : g x = χ := by
    apply Subtype.ext
    change f x.val = χ.val
    rw [← hz, he]
    rfl
  exact heq.symm ▸ hχ

theorem cyclotomicSelmerCharacterMap_apply_mk (z : Z1 ρ)
    (hz : (Submodule.Quotient.mk z : H1 ρ) ∈ S) (u : H) :
    (cyclotomicSelmerCharacterMap l e ⟨Submodule.Quotient.mk z, hz⟩).val.val u = z.val u.val := rfl

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.cyclotomicSelmerCharacterMap_apply_mk
