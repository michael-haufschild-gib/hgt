import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.AbsoluteSelmerInflation
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.SelmerAtAbsoluteValuations

/-! Indexing local conditions by valuation rings makes the Selmer
condition compatible with extension of the underlying number field. -/

noncomputable section

open NumberField IsDedekindDomain ReciprocityTheory.Gal
open WindowedLandauTheory.GaloisCohomology WindowedLandauTheory.ConjugateSelfDual
open scoped Classical

namespace ReciprocityTheory.Gal

variable {R G M : Type*} [CommRing R] [Group G] [TopologicalSpace G]
  [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul R M]

theorem resH1_bot_eq_zero (ρ : Representation R G M) (x : H1 ρ) :
    resH1 ρ (⊥ : Subgroup G).subtype continuous_subtype_val x = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [resH1, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
  have hz := z.property.2 1 1
  simp only [one_mul, map_one, Module.End.one_apply] at hz
  have hz₀ : z.val 1 = 0 := left_eq_add.mp hz
  refine (mem_coboundaries1 _ _).mpr ⟨0, fun u => ?_⟩
  change z.val u.val = ρ u.val 0 - 0
  rw [map_zero, sub_zero, Subgroup.mem_bot.mp u.property, hz₀]

end ReciprocityTheory.Gal

namespace UpperTheory.V.LDataCardLeFinrank

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
  {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M]

variable (F) in
def valuationSelmerSubgroup (l : ℕ) (A : ValuationSubring Ω) : Subgroup (G F Ω) :=
  if A.valuation (l : Ω) < 1 then Dec (F := F) A else Ine (F := F) A

theorem absoluteSelmer_eq_valuationSelmer [IsAlgClosure F Ω]
    (l : ℕ) [Fact l.Prime] (ρ : Representation R (G F Ω) M) :
    absoluteSelmer ρ (Above F l) =
      Sha1 ρ (fun A : ValuationSubring Ω => (valuationSelmerSubgroup F l A).subtype)
        (fun _ => continuous_subtype_val) := by
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  ext x
  rw [mem_absoluteSelmer]
  change _ ↔ x ∈ (⨅ A : ValuationSubring Ω,
    (resH1 ρ (valuationSelmerSubgroup F l A).subtype continuous_subtype_val).ker)
  rw [Submodule.mem_iInf]
  let trivial (D : Subgroup (G F Ω)) := resH1 ρ D.subtype continuous_subtype_val x = 0
  change _ ↔ ∀ A, trivial (valuationSelmerSubgroup F l A)
  constructor
  · rintro ⟨hD, hI⟩ A
    by_cases hA : A = ⊤
    · have he : valuationSelmerSubgroup F l A = ⊥ := by
        rw [valuationSelmerSubgroup, if_neg (not_valuation_prime_lt_one_of_top hA l),
          inertia_eq_bot_of_valuationRing_top hA]
      rw [he]
      exact resH1_bot_eq_zero ρ x
    · obtain ⟨v, hv⟩ := exists_placeOver_of_ne_top (F := F) A hA
      by_cases hp : v ∈ Above F l
      · have he : valuationSelmerSubgroup F l A = Dec (F := F) A :=
          if_pos ((valuation_prime_lt_one_iff_above hv l).2 hp)
        rw [he]
        exact hD v hp A hv
      · have he : valuationSelmerSubgroup F l A = Ine (F := F) A :=
          if_neg (fun ht => hp ((valuation_prime_lt_one_iff_above hv l).1 ht))
        rw [he]
        exact hI v hp A hv
  · intro h
    constructor
    · intro v hv A hA
      have he : valuationSelmerSubgroup F l A = Dec (F := F) A :=
        if_pos ((valuation_prime_lt_one_iff_above hA l).2 hv)
      have h' := h A
      rw [he] at h'
      exact h'
    · intro v hv A hA
      have he : valuationSelmerSubgroup F l A = Ine (F := F) A :=
        if_neg (fun ht => hv ((valuation_prime_lt_one_iff_above hA l).1 ht))
      have h' := h A
      rw [he] at h'
      exact h'

end UpperTheory.V.LDataCardLeFinrank

#print axioms UpperTheory.V.LDataCardLeFinrank.absoluteSelmer_eq_valuationSelmer
