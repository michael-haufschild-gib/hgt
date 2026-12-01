import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.UnramifiedAdditiveCharacters
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.ValuationSubringGaloisTransport

/-! Conjugation preserves the two local vanishing conditions on
additive characters of a normal subgroup. The subgroup itself acts
trivially because these characters are additive. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual

namespace UpperTheory.V.Kum

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    (H : Subgroup (G F Ω)) [H.Normal]

def characterConjugation (g : G F Ω) : H →* H :=
  MonoidHom.codRestrict ((MulAut.conj g⁻¹).toMonoidHom.comp H.subtype) H fun h => by
    change g⁻¹ * h.val * (g⁻¹)⁻¹ ∈ H
    exact Subgroup.Normal.conj_mem inferInstance h.val h.property g⁻¹

@[simp] theorem characterConjugation_val (g : G F Ω) (u : H) :
    (characterConjugation H g u).val = g⁻¹ * u.val * g := by
  change g⁻¹ * u.val * (g⁻¹)⁻¹ = _
  rw [inv_inv]

theorem continuous_characterConjugation (g : G F Ω) : Continuous (characterConjugation H g) := by
  apply Continuous.subtype_mk
  change Continuous (fun u : H => g⁻¹ * u.val * g)
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem comp_characterConjugation_mem (N : ℕ)
    (g : G F Ω) {χ : H → M} (hχ : χ ∈ XDual N H R M) :
    χ ∘ characterConjugation H g ∈ XDual N H R M := by
  let σ := g.toRingEquiv
  let φ := (MulAut.conj g⁻¹).toMonoidHom
  have hφ (u : G F Ω) (x : Ω) : σ (φ u x) = u (σ x) := by
    change g ((g⁻¹ * u * (g⁻¹)⁻¹) x) = u (g x)
    rw [inv_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    exact g.apply_symm_apply _
  have hlocal (A : ValuationSubring Ω) :=
    valuationSubring_galois_transport σ φ hφ (A.comap σ.toRingHom) A (fun _ => Iff.rfl)
  refine ⟨hχ.1.comp_continuous (continuous_characterConjugation H g),
    fun u v => ?_, fun A u hu => ?_, fun A hA u hu => ?_⟩
  · exact (congrArg χ (map_mul (characterConjugation H g) u v)).trans (hχ.2.1 _ _)
  · exact hχ.2.2.1 (A.comap σ.toRingHom) _ ((hlocal A).2 u.val |>.mpr hu)
  · have h' : (A.comap σ.toRingHom).valuation (N : Ω) < 1 := by
      rw [valuation_comap_lt_one (σ := σ) (A := A.comap σ.toRingHom) (A' := A) (fun _ => Iff.rfl),
        map_natCast]
      exact hA
    exact hχ.2.2.2 (A.comap σ.toRingHom) h' _ ((hlocal A).1 u.val |>.mpr hu)

theorem characterConjugation_inner (N : ℕ) (g : H) (χ : XDual N H R M) (u : H) :
    χ.val (characterConjugation H g.val u) = χ.val u := by
  have h : g * characterConjugation H g.val u = u * g := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, characterConjugation_val]
    simp only [← mul_assoc, mul_inv_cancel, one_mul]
  have hχ := congrArg χ.val h
  rw [χ.property.2.1, χ.property.2.1, add_comm (χ.val g)] at hχ
  exact add_right_cancel hχ

/-- The action on locally constant additive characters is by inverse conjugation. -/
def additiveCharacterRepresentation (N : ℕ) : Representation R (G F Ω) (XDual N H R M) where
  toFun g :=
    { toFun := fun χ => ⟨χ.val ∘ characterConjugation H g,
        comp_characterConjugation_mem H N g χ.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro χ
    apply Subtype.ext
    funext u
    change χ.val (characterConjugation H 1 u) = χ.val u
    exact congrArg χ.val (Subtype.ext (by simp))
  map_mul' g h := by
    apply LinearMap.ext
    intro χ
    apply Subtype.ext
    funext u
    change χ.val (characterConjugation H (g * h) u) =
      χ.val (characterConjugation H h (characterConjugation H g u))
    exact congrArg χ.val (Subtype.ext (by simp only [characterConjugation_val, mul_inv_rev, mul_assoc]))

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.additiveCharacterRepresentation
