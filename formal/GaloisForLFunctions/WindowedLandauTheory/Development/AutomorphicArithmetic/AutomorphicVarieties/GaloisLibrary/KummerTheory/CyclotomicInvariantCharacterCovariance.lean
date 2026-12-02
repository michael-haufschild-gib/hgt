import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicEquivariantCharacters
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicTwistedCharacters

/-! Invariance of an additive cyclotomic character gives covariance
under conjugation. On the infinite fixing group the character
therefore has the form needed for finite-level descent. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open WindowedLandauTheory.GaloisCohomology Multiplicative UpperTheory.V.Tower UpperTheory.V.LDataCardLeFinrank

namespace UpperTheory.V.Kum

variable {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω]
  (l : ℕ) [Fact l.Prime] (E : ℕ)

local notation "H" => MonoidHom.ker (cycZ L Ω l)
local notation "X" => Representation.invariants (cyclotomicCharacterTwist (F := L) (Ω := Ω) l l (E : ℤ))

/-- View the additive invariant character as a homomorphism into a multiplicative group. -/
def invariantCyclotomicCharacterHom (χ : X) : H →* Multiplicative (QZ l) where
  toFun x := ofAdd (χ.val.val x)
  map_one' := by
    apply toAdd.injective
    have h := χ.val.property.2.1 1 1
    rw [mul_one] at h
    exact left_eq_add.mp h
  map_mul' x y := congrArg ofAdd (χ.val.property.2.1 x y)

theorem invariantCyclotomicCharacterHom_injective :
    Function.Injective (invariantCyclotomicCharacterHom (L := L) (Ω := Ω) l E) := by
  intro χ ψ he
  apply Subtype.ext
  apply Subtype.ext
  funext x
  exact congrArg (fun f : H →* Multiplicative (QZ l) => toAdd (f x)) he

theorem invariantCyclotomicCharacterHom_equivariant (χ : X) :
    IsCyclotomicEquivariantCharacter l E H inferInstance (invariantCyclotomicCharacterHom l E χ) := by
  refine ⟨χ.val.property.1.isOpen_fiber 0, ?_, ?_⟩
  · rintro x ⟨A, hx⟩
    apply toAdd.injective
    exact χ.val.property.2.2.1 A x hx
  · intro g x
    apply toAdd.injective
    let ρ := absoluteQzTwist L Ω l (E : ℤ)
    let y := characterConjugation H g⁻¹ x
    have hy : y = ⟨g * x.val * g⁻¹, (inferInstance : (H).Normal).conj_mem x.val x.2 g⟩ := by
      apply Subtype.ext
      exact (characterConjugation_val H g⁻¹ x).trans (by rw [inv_inv])
    have hInv := (Representation.mem_invariants _ _).mp χ.2 g⁻¹
    have hxy : ρ g⁻¹ (χ.val.val y) = χ.val.val x :=
      congrArg (fun φ : cyclotomicCharacterModule (F := L) (Ω := Ω) l l => φ.val x) hInv
    change χ.val.val ⟨g * x.val * g⁻¹, _⟩ = ρ g (χ.val.val x)
    rw [← hy, ← hxy, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.invariantCyclotomicCharacterHom_equivariant
