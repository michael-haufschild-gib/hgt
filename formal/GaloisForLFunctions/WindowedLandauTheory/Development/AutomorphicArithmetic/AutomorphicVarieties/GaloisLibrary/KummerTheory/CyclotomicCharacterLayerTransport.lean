import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicKernelFieldEquiv
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicTwistedCharacters
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.AdditiveCharacterFieldTransport
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.ValuationSubringGaloisTransport
import Mathlib.RepresentationTheory.Invariants

/-! Conjugation and scalar twisting commute with transport from a
cyclotomic layer to the base. This identifies invariant submodules
of the two character representations. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open WindowedLandauTheory.GaloisCohomology UpperTheory.V.Two

namespace UpperTheory.V.Kum

variable (F E Ω : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Field Ω] [Algebra F E] [Algebra F Ω] [Algebra E Ω] [IsScalarTower F E Ω]
    [IsAlgClosure F Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime]
    (h : (cycZ F Ω l).ker ≤ galOf F E Ω) (N : ℕ) (e : ℤ)

local notation "HF" => MonoidHom.ker (cycZ F Ω l)
local notation "HE" => MonoidHom.ker (cycZ E Ω l)
local notation "ψ" => cyclotomicKernelFieldEquiv F E Ω l h
local notation "π" => galEmb F E Ω
local notation "DF" => cyclotomicCharacterModule (F := F) (Ω := Ω) l N
local notation "DE" => cyclotomicCharacterModule (F := E) (Ω := Ω) l N
local notation "TF" => cyclotomicCharacterTwist (F := F) (Ω := Ω) l N e
local notation "TE" => cyclotomicCharacterTwist (F := E) (Ω := Ω) l N e

def cyclotomicCharacterFieldEquiv : DF ≃ₗ[ℤ_[l]] DE :=
  xDualFieldEquiv N ψ (fun A u => (valuationSubring_galois_transport (RingEquiv.refl Ω)
    π (fun _ _ => rfl) A A (fun _ => Iff.rfl)).2 u.val)
    (fun A u => (valuationSubring_galois_transport (RingEquiv.refl Ω)
      π (fun _ _ => rfl) A A (fun _ => Iff.rfl)).1 u.val)

private theorem cyclotomicCharacterFieldEquiv_twist (g : G E Ω) (χ : DF) :
    cyclotomicCharacterFieldEquiv F E Ω l h N (TF (π g) χ) =
      TE g (cyclotomicCharacterFieldEquiv F E Ω l h N χ) := by
  apply Subtype.ext
  funext u
  have hc : ψ (characterConjugation HE g u) = characterConjugation HF (π g) (ψ u) := by
    apply Subtype.ext
    simp only [cyclotomicKernelFieldEquiv_val, characterConjugation_val, map_mul, map_inv]
  change ((cycZ F Ω l (π g) ^ (-e) : ℤ_[l]ˣ) : ℤ_[l]) • χ.val (characterConjugation HF (π g) (ψ u)) =
    ((cycZ E Ω l g ^ (-e) : ℤ_[l]ˣ) : ℤ_[l]) • χ.val (ψ (characterConjugation HE g u))
  rw [hc, cycZ_galEmb]

def cyclotomicCharacterInvariantsFieldEquiv :
    Representation.invariants ((TF).comp (galOf F E Ω).subtype) ≃ₗ[ℤ_[l]] (TE).invariants := by
  let f := cyclotomicCharacterFieldEquiv F E Ω l h N
  let U := Representation.invariants ((TF).comp (galOf F E Ω).subtype)
  let V := (TE).invariants
  have hmem (χ : DF) : f χ ∈ V ↔ χ ∈ U := by
    rw [Representation.mem_invariants, Representation.mem_invariants]
    constructor
    · intro hχ g
      obtain ⟨a, rfl⟩ := (galOfMulEquiv F E Ω).surjective g
      apply f.injective
      rw [show ((TF).comp (galOf F E Ω).subtype) ((galOfMulEquiv F E Ω) a) χ =
          TF (π a) χ from rfl,
        cyclotomicCharacterFieldEquiv_twist F E Ω l h N e, hχ]
    · intro hχ a
      rw [← cyclotomicCharacterFieldEquiv_twist F E Ω l h N e]
      exact congrArg f (hχ (galOfMulEquiv F E Ω a))
  exact (f.submoduleMap U).trans (LinearEquiv.ofEq _ _ (by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext x
    change f.symm x ∈ U ↔ x ∈ V
    rw [← hmem, LinearEquiv.apply_symm_apply]))

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.cyclotomicCharacterInvariantsFieldEquiv
