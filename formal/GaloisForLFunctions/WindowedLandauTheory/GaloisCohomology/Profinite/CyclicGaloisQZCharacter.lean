import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CyclicCharacterCarry
import GaloisForLFunctions.HTGeometry.ABHN.CyclicGaloisH2CarryNormQuotient

/-! The exponent of a cyclic Galois group gives a faithful character into the
rational circle. Every rational-circle character is a multiple of this one. -/

namespace GroundTheory.ProfCoh

open GaloisForLFunctions.HTGeometry.ABHN

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)]

noncomputable def cyclicGaloisQZCharacter : Additive Gal(L/K) →+ QZ :=
  letI : NeZero (Module.finrank K L) := ⟨Module.finrank_pos.ne'⟩
  (QZ.zmodToQZ (Module.finrank K L)).comp (cyclicGaloisExponentAddHom K L)

theorem cyclicGaloisQZCharacter_injective : Function.Injective (cyclicGaloisQZCharacter K L) := by
  letI : NeZero (Module.finrank K L) := ⟨Module.finrank_pos.ne'⟩
  exact (QZ.zmodToQZ_injective _).comp
    ((cyclicGaloisExponent_bijective K L).1.comp Additive.toMul.injective)

theorem exists_nsmul_cyclicGaloisCharacter (χ : Additive Gal(L/K) →+ QZ) :
    letI : NeZero (Module.finrank K L) := ⟨Module.finrank_pos.ne'⟩
    ∃ k : ℕ, χ = k • ((QZ.zmodToQZ (Module.finrank K L)).comp (cyclicGaloisExponentAddHom K L)) := by
  letI : NeZero (Module.finrank K L) := ⟨Module.finrank_pos.ne'⟩
  let g := cyclicGaloisGenerator K L
  have ht : Module.finrank K L • χ (Additive.ofMul g) = 0 := by
    rw [← map_nsmul, ← ofMul_pow, ← cyclicGaloisGenerator_orderOf K L]
    change χ (Additive.ofMul (g ^ orderOf g)) = 0
    rw [pow_orderOf_eq_one, ofMul_one, map_zero]
  obtain ⟨k, hk⟩ := QZ.exists_eq_nsmul_mk_one_div Module.finrank_pos ht
  let ψ := k • ((QZ.zmodToQZ (Module.finrank K L)).comp (cyclicGaloisExponentAddHom K L))
  have hgen : χ (Additive.ofMul g) = ψ (Additive.ofMul g) := by
    change χ (Additive.ofMul g) = k • QZ.zmodToQZ (Module.finrank K L) (cyclicGaloisExponent K L g)
    rw [cyclicGaloisExponent_generator, QZ.zmodToQZ_one]
    exact hk
  refine ⟨k, AddMonoidHom.ext fun x => ?_⟩
  have hx := cyclicGaloisGenerator_spec K L x.toMul
  rw [← mem_powers_iff_mem_zpowers] at hx
  obtain ⟨j, hj⟩ := hx
  have hx' : x = j • Additive.ofMul g := by
    apply Additive.toMul.injective
    exact hj.symm
  change χ x = ψ x
  rw [hx', map_nsmul, map_nsmul, hgen]

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.cyclicGaloisQZCharacter_injective
#print axioms GroundTheory.ProfCoh.exists_nsmul_cyclicGaloisCharacter
