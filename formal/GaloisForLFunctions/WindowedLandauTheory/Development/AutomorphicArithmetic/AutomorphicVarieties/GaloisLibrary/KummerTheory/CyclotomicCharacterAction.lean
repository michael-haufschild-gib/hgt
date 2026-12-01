import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.GaloisCharacterConjugation
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicFixingCharacters
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.AbsoluteCharacterExtension
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicDualModule
import Mathlib.RepresentationTheory.Basic

/-! Continuous additive characters of the infinite cyclotomic fixing
group are fixed by conjugation at a finite cyclotomic level. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open WindowedLandauTheory.GaloisCohomology UpperTheory.V.Tower

namespace UpperTheory.V.Kum

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    (l : ℕ) [Fact l.Prime] (N : ℕ)

abbrev cyclotomicCharacterModule := XDual N (cycZ F Ω l).ker ℤ_[l] (QZ l)

abbrev cyclotomicCharacterRepresentation :
    Representation ℤ_[l] (G F Ω) (cyclotomicCharacterModule (F := F) (Ω := Ω) l N) :=
  additiveCharacterRepresentation (cycZ F Ω l).ker N

def cyclotomicDualRepresentation : Representation ℤ_[l] (G F Ω) (XN l F Ω N) :=
  Representation.linHom (cyclotomicCharacterRepresentation (F := F) (Ω := Ω) l N)
    (Representation.trivial ℤ_[l] (G F Ω) (QZ l))

theorem cyclotomicDualRepresentation_apply (g : G F Ω) (x : XN l F Ω N)
    (χ : cyclotomicCharacterModule (F := F) (Ω := Ω) l N) :
    cyclotomicDualRepresentation l N g x χ =
      x (cyclotomicCharacterRepresentation l N g⁻¹ χ) := rfl

theorem exists_cyclotomicLayer_fixing_character [IsAlgClosure F Ω]
    (χ : cyclotomicCharacterModule (F := F) (Ω := Ω) l N) :
    ∃ n, ∀ g ∈ cyclotomicFixingSubgroup F Ω l n, cyclotomicCharacterRepresentation l N g χ = χ := by
  let H := (cycZ F Ω l).ker
  let K := cyclotomicFixingSubgroup F Ω l
  have hH : (H : Set (G F Ω)) = ⋂ n, (K n : Set (G F Ω)) := by
    change ((cycZ F Ω l).ker : Set (G F Ω)) = _
    rw [← infiniteCyclotomicFixingSubgroup_eq_ker_cycZ F Ω l, infiniteCyclotomicFixingSubgroup]
    exact Subgroup.coe_iInf
  let f : H →* Multiplicative (QZ l) :=
    { toFun := fun u => Multiplicative.ofAdd (χ.val u)
      map_one' := by
        apply Multiplicative.toAdd.injective
        change χ.val 1 = 0
        have h := χ.property.2.1 1 1
        rw [mul_one] at h
        exact left_eq_add.mp h
      map_mul' := fun u v => congrArg Multiplicative.ofAdd (χ.property.2.1 u v) }
  have hf : IsOpen (f.ker : Set H) := χ.property.1.isOpen_fiber 0
  obtain ⟨n, ψ, -, -, hψ⟩ :=
    extend_absolute_character H K (cyclotomicFixingSubgroup_antitone F Ω l)
      (isClosed_cyclotomicFixingSubgroup F Ω l) hH f hf ∅ isClosed_empty (fun _ h => h.elim)
  have hle : H ≤ K n := by
    intro u hu
    change u ∈ (H : Set (G F Ω)) at hu
    rw [hH] at hu
    exact Set.mem_iInter.mp hu n
  refine ⟨n, fun g hg => ?_⟩
  apply Subtype.ext
  funext u
  let u' := characterConjugation H g u
  let v : K n := ⟨g, hg⟩
  let z : K n := ⟨u.val, hle u.property⟩
  have hconj : (⟨u'.val, hle u'.property⟩ : K n) = v⁻¹ * z * v := by
    apply Subtype.ext
    exact characterConjugation_val H g u
  change χ.val u' = χ.val u
  apply Multiplicative.ofAdd.injective
  change f u' = f u
  rw [← hψ u' (hle u'.property), ← hψ u (hle u.property), hconj, map_mul, map_mul, map_inv]
  rw [mul_comm (ψ v)⁻¹ (ψ z), mul_assoc, inv_mul_cancel, mul_one]

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.exists_cyclotomicLayer_fixing_character
