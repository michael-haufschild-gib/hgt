import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicEquivariantCharacters

/-! Bounded equivariant characters of the finite cyclotomic layers
restrict to later layers and to the infinite fixing group. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open WindowedLandauTheory.GaloisCohomology Multiplicative UpperTheory.V.Kum

namespace UpperTheory.V.ZK

variable {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
  (l E : ℕ) [Fact l.Prime]

def BoundedCyclotomicCharacters (n : ℕ) :=
  let K := cyclotomicFixingSubgroup L Ω l n
  {ψ : K →* Multiplicative (QZ l) //
    IsCyclotomicEquivariantCharacter l E K (cyclotomicFixingSubgroup_normal l n) ψ ∧
      ∀ x, (l : ℤ_[l]) ^ n • toAdd (ψ x) = 0}

namespace BoundedCyclotomicCharacters

variable {l E} {n m : ℕ}

def restrict (ψ : BoundedCyclotomicCharacters (L := L) (Ω := Ω) l E n) (h : n ≤ m) :
    BoundedCyclotomicCharacters (L := L) (Ω := Ω) l E m := by
  let hsub := cyclotomicFixingSubgroup_antitone L Ω l h
  refine ⟨ψ.val.comp (Subgroup.inclusion hsub),
    restrict_cyclotomicEquivariantCharacter l E hsub ψ.2.1, ?_⟩
  intro x
  let a := toAdd (ψ.val (Subgroup.inclusion hsub x))
  have ha : (l : ℤ_[l]) ^ n • a = 0 := ψ.2.2 (Subgroup.inclusion hsub x)
  change (l : ℤ_[l]) ^ m • a = 0
  calc
    _ = (l : ℤ_[l]) ^ (m - n + n) • a :=
      congrArg (fun i : ℕ => (l : ℤ_[l]) ^ i • a) (Nat.sub_add_cancel h).symm
    _ = 0 := by rw [pow_add, mul_smul, ha, smul_zero]

def toInfinite (ψ : BoundedCyclotomicCharacters (L := L) (Ω := Ω) l E n) :
    (cycZ L Ω l).ker →* Multiplicative (QZ l) :=
  ψ.val.comp (Subgroup.inclusion (cyclotomicKernel_le_fixingSubgroup l n))

theorem toInfinite_restrict (ψ : BoundedCyclotomicCharacters (L := L) (Ω := Ω) l E n) (h : n ≤ m) :
    (restrict ψ h).toInfinite = ψ.toInfinite :=
  MonoidHom.ext fun _ => rfl

end BoundedCyclotomicCharacters

end UpperTheory.V.ZK

#print axioms UpperTheory.V.ZK.BoundedCyclotomicCharacters.toInfinite_restrict
