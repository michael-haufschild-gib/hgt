import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicFixingSubgroups

/-! The fixing subgroups of the explicit cyclotomic fields are the
kernels of the cyclotomic character modulo the corresponding prime
powers. Their intersection is the kernel of the full character. -/

noncomputable section

open NumberField Polynomial IntermediateField
open WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal

namespace UpperTheory.V.Kum

variable (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (l : ℕ) [Fact l.Prime]

theorem cyclotomicFixingSubgroup_eq_ker_cycMod (n : ℕ) :
    cyclotomicFixingSubgroup F Ω l n = (cycMod (F := F) (Ω := Ω) l n).ker := by
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero n (Fact.out : l.Prime).ne_zero⟩
  have hp : (X ^ l ^ n - 1 : F[X]) ≠ 0 := by
    simpa only [C_1] using X_pow_sub_C_ne_zero (Nat.pos_of_neZero (l ^ n)) (1 : F)
  have hroot (z : Ω) : z ∈ (X ^ l ^ n - 1 : F[X]).rootSet Ω ↔ z ^ l ^ n = 1 := by
    rw [mem_rootSet_of_ne hp]
    simp only [map_sub, map_pow, aeval_X, map_one, sub_eq_zero]
  ext σ
  have hred : σ ∈ (cycMod (F := F) (Ω := Ω) l n).ker ↔
      ((cycZ F Ω l σ).val.toZModPow n) = 1 := by
    rw [MonoidHom.mem_ker, Units.ext_iff]
    rfl
  rw [hred]
  have hspec (z : Ω) (hz : z ^ l ^ n = 1) :
      σ z = z ^ ((cycZ F Ω l σ).val.toZModPow n).val :=
    cyclotomicCharacter.spec l (MulSemiringAction.toRingAut (G F Ω) Ω σ) z hz
  constructor
  · intro h
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (l ^ n)
    have hz : ζ ∈ Fn F Ω l n := IntermediateField.subset_adjoin _ _ ((hroot ζ).mpr hζ.pow_eq_one)
    have he := hspec ζ hζ.pow_eq_one
    rw [(IntermediateField.mem_fixingSubgroup_iff _ _).mp h ζ hz] at he
    have he' : ζ ^ ((cycZ F Ω l σ).val.toZModPow n).val = ζ ^ 1 := he.symm.trans (pow_one ζ).symm
    have ho : IsOfFinOrder ζ := orderOf_pos_iff.mp (by
      rw [← hζ.eq_orderOf]
      exact Nat.pos_of_neZero (l ^ n))
    have hmod := ho.pow_eq_pow_iff_modEq.mp he'
    rw [← hζ.eq_orderOf] at hmod
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    rwa [ZMod.natCast_zmod_val, Nat.cast_one] at hcast
  · intro h
    change σ ∈ (IntermediateField.adjoin F ((X ^ l ^ n - 1 : F[X]).rootSet Ω)).fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    change ∀ x ∈ IntermediateField.adjoin F ((X ^ l ^ n - 1 : F[X]).rootSet Ω), σ • x = x
    rw [IntermediateField.forall_mem_adjoin_smul_eq_self_iff]
    intro z hz
    have hz' := (hroot z).mp hz
    change σ z = z
    rw [hspec z hz', h, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hz', pow_one]

theorem infiniteCyclotomicFixingSubgroup_eq_ker_cycZ :
    infiniteCyclotomicFixingSubgroup F Ω l = (cycZ F Ω l).ker := by
  ext σ
  rw [infiniteCyclotomicFixingSubgroup, Subgroup.mem_iInf, MonoidHom.mem_ker]
  simp only [cyclotomicFixingSubgroup_eq_ker_cycMod, MonoidHom.mem_ker]
  constructor
  · intro h
    apply Units.ext
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    have hn : PadicInt.toZModPow n (cycZ F Ω l σ).val = 1 := congrArg Units.val (h n)
    simpa only [Units.val_one, map_one] using hn
  · intro h n
    change Units.map (PadicInt.toZModPow n : ℤ_[l] →+* ZMod (l ^ n)).toMonoidHom (cycZ F Ω l σ) = 1
    rw [h, map_one]

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.infiniteCyclotomicFixingSubgroup_eq_ker_cycZ
