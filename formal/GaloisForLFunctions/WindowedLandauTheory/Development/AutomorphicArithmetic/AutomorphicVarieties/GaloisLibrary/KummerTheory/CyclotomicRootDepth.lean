import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicFixingCharacters
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.PadicCyclotomicUnitReduction
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.Minpoly.Finite

/-! The maximal depth of the prime-power roots of unity in a number
field is finite and detects the trivial stages of the cyclotomic
character. -/

noncomputable section

open NumberField Polynomial ReciprocityTheory.Gal UpperTheory.V.FW UpperTheory.V.Kum
open WindowedLandauTheory.ConjugateSelfDual

namespace UpperTheory.V.Tower

variable (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F]

def cZero : ℕ := sSup {c : ℕ | ∃ ζ : F, IsPrimitiveRoot ζ (l ^ c)}

def HasMuQ : Prop := ∃ ζ : F, IsPrimitiveRoot ζ (l ^ ee l)

private theorem root_depth_le_finrank {c : ℕ} (h : ∃ ζ : F, IsPrimitiveRoot ζ (l ^ c)) :
    c ≤ Module.finrank ℚ F := by
  have hp : l.Prime := Fact.out
  obtain ⟨ζ, hζ⟩ := h
  have h₁ : (l ^ c).totient ≤ Module.finrank ℚ F := by
    rw [← Polynomial.natDegree_cyclotomic (l ^ c) ℚ,
      Polynomial.cyclotomic_eq_minpoly_rat hζ (pow_pos hp.pos c)]
    exact minpoly.natDegree_le ζ
  cases c with
  | zero => exact Nat.zero_le _
  | succ c =>
    rw [Nat.totient_prime_pow_succ hp] at h₁
    have h₂ : c < l ^ c := Nat.lt_pow_self hp.one_lt
    have h₃ : 1 ≤ l - 1 := by have := hp.two_le; omega
    have h₄ := Nat.mul_le_mul_left (l ^ c) h₃
    omega

theorem exists_primitiveRoot_iff_le_cZero (c : ℕ) :
    (∃ ζ : F, IsPrimitiveRoot ζ (l ^ c)) ↔ c ≤ cZero l F := by
  have hp : l.Prime := Fact.out
  have hb : BddAbove {c : ℕ | ∃ ζ : F, IsPrimitiveRoot ζ (l ^ c)} :=
    ⟨_, fun _ h => root_depth_le_finrank l F h⟩
  refine ⟨fun h => le_csSup hb h, fun h => ?_⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : F, IsPrimitiveRoot ζ (l ^ cZero l F) :=
    Nat.sSup_mem (s := {c : ℕ | ∃ ζ : F, IsPrimitiveRoot ζ (l ^ c)}) ⟨0, 1, by simp⟩ hb
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  exact ⟨ζ ^ l ^ d, hζ.pow (pow_pos hp.pos _) (by rw [hd, pow_add, mul_comm])⟩

theorem hasMuQ_iff_le_cZero : HasMuQ l F ↔ ee l ≤ cZero l F :=
  exists_primitiveRoot_iff_le_cZero l F (ee l)

theorem cycZ_range_le_ker_redU (Ω : Type) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {c : ℕ} (h : ∃ ζ : F, IsPrimitiveRoot ζ (l ^ c)) :
    (cycZ F Ω l).range ≤ (redU l c).ker := by
  rintro _ ⟨g, rfl⟩
  rw [MonoidHom.mem_ker]
  have hg : g ∈ cyclotomicFixingSubgroup F Ω l c := by
    obtain ⟨ζ, hζ⟩ := h
    have hζ' := hζ.map_of_injective (algebraMap F Ω).injective
    change g ∈ (Fn F Ω l c).fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff, Fn]
    change ∀ x ∈ IntermediateField.adjoin F ((Polynomial.X ^ l ^ c - 1 : F[X]).rootSet Ω),
      g • x = x
    rw [IntermediateField.forall_mem_adjoin_smul_eq_self_iff]
    intro x hx
    have hx' := (Polynomial.mem_rootSet.mp hx).2
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, sub_eq_zero] at hx'
    obtain ⟨i, -, rfl⟩ := hζ'.eq_pow_of_pow_eq_one hx'
    change g ((algebraMap F Ω ζ) ^ i) = _
    rw [map_pow, g.commutes]
  rw [cyclotomicFixingSubgroup_eq_ker_cycMod, MonoidHom.mem_ker] at hg
  exact hg

end UpperTheory.V.Tower

#print axioms UpperTheory.V.Tower.exists_primitiveRoot_iff_le_cZero
#print axioms UpperTheory.V.Tower.cycZ_range_le_ker_redU
