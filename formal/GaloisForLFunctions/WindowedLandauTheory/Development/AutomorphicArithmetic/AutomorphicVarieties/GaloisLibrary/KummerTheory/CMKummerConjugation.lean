import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.KummerCocycleRadical
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CMUnitPowerClasses
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.RelativeAutomorphismConjugation

/-! Complex conjugation sends the Kummer radical of an invariant
character to its inverse modulo powers. The product of a root and its
conjugate is fixed by the absolute Galois group. -/

noncomputable section

open NumberField GlobalTheory.Reciprocity

namespace UpperTheory.V.Kum

variable (K Ω : Type) [Field K] [NumberField K] [IsCMField K]
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]

private theorem complexConj_primitiveRoot {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    IsCMField.complexConj K ζ = ζ⁻¹ := by
  let f : K →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  let u := Units.mk0 (f ζ) ((map_ne_zero f).mpr (hζ.ne_zero (NeZero.ne n)))
  have hu : u ∈ rootsOfUnity n ℂ := by
    rw [mem_rootsOfUnity]
    apply Units.ext
    change (f ζ) ^ n = 1
    rw [← map_pow, hζ.pow_eq_one, map_one]
  apply f.injective
  rw [IsCMField.complexEmbedding_complexConj, map_inv₀]
  exact Complex.conj_rootsOfUnity hu

variable {F : Type} [Field F] [Algebra F K] [Algebra F Ω]
    [IsScalarTower F K Ω] [Normal F K]

theorem cm_radical_mul_conj_mem_powers {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (t : Gal(Ω/F))
    (ht : (AlgEquiv.restrictNormalHom K t).toRingEquiv = (IsCMField.complexConj K).toRingEquiv)
    (φ : Gal(Ω/K) → ZMod n)
    (hφ : ∀ g, φ (relativeAutConj F K Ω t.symm g) = φ g)
    (β : Ω) (a : Kˣ) (hβ : β ^ n = algebraMap K Ω a)
    (h : ∀ g : Gal(Ω/K), g β = (algebraMap K Ω ζ) ^ (φ g).val * β) :
    a * cmConjUnit K a ∈ (powMonoidHom n : Kˣ →* Kˣ).range := by
  let z := algebraMap K Ω ζ
  have hz : z ≠ 0 := (map_ne_zero (algebraMap K Ω)).mpr (hζ.ne_zero (NeZero.ne n))
  have ht_apply (x : K) : t (algebraMap K Ω x) = algebraMap K Ω (IsCMField.complexConj K x) := by
    rw [← AlgEquiv.restrictNormal_commutes t K]
    exact congrArg (fun g : K ≃+* K => algebraMap K Ω (g x)) ht
  have htz : t z = z⁻¹ := by
    rw [show z = algebraMap K Ω ζ from rfl, ht_apply, complexConj_primitiveRoot K hζ, map_inv₀]
  have hβne : β ≠ 0 := by
    rintro rfl
    exact (map_ne_zero (algebraMap K Ω)).mpr (Units.ne_zero a)
      (hβ.symm.trans (zero_pow (NeZero.ne n)))
  have hfix (g : Gal(Ω/K)) : g (β * t β) = β * t β := by
    let u := relativeAutConj F K Ω t.symm g
    have hu : t (u β) = g (t β) := by
      rw [show u β = t.symm (g (t β)) from rfl, t.apply_symm_apply]
    have he := congrArg t (h u)
    rw [hu, map_mul, map_pow, htz, show φ u = φ g from hφ g] at he
    rw [map_mul, h g, he, ← mul_mul_mul_comm, ← mul_pow, mul_inv_cancel₀ hz, one_pow, one_mul]
  letI : IsGalois K Ω := {}
  obtain ⟨b, hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (β * t β)).2 hfix
  have hbne : b ≠ 0 := by
    intro e
    rw [e, map_zero] at hb
    exact mul_ne_zero hβne ((map_ne_zero t).mpr hβne) hb.symm
  refine ⟨Units.mk0 b hbne, ?_⟩
  apply Units.ext
  apply (algebraMap K Ω).injective
  change algebraMap K Ω (b ^ n) = algebraMap K Ω ((a : K) * IsCMField.complexConj K (a : K))
  rw [map_pow, hb, mul_pow, hβ, ← map_pow, hβ, ht_apply, map_mul]

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.cm_radical_mul_conj_mem_powers
