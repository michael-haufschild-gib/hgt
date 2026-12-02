import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.FieldTheory.KrullTopology
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Restriction to the field of roots of unity gives the absolute cyclotomic
character at finite modulus. Its kernel is the open fixing subgroup of that field. -/

noncomputable section

open IntermediateField

namespace GroundTheory.ProfCoh.CyclotomicLayer

local notation "ℚ̄" => AlgebraicClosure ℚ

def rootsOfUnityField (m : ℕ) : IntermediateField ℚ ℚ̄ :=
  adjoin ℚ {x : ℚ̄ | x ^ m = 1}

theorem rootsOfUnityField_eq_adjoin {m : ℕ} [NeZero m] {ζ : ℚ̄} (hζ : IsPrimitiveRoot ζ m) :
    rootsOfUnityField m = ℚ⟮ζ⟯ := by
  refine le_antisymm (adjoin_le_iff.mpr fun x hx => ?_) (adjoin_le_iff.mpr ?_)
  · obtain ⟨j, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
    exact pow_mem (mem_adjoin_simple_self ℚ ζ) j
  · rw [Set.singleton_subset_iff]
    exact subset_adjoin ℚ _ hζ.pow_eq_one

instance (m : ℕ) [NeZero m] : IsCyclotomicExtension {m} ℚ (rootsOfUnityField m) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℚ̄ m
  rw [rootsOfUnityField_eq_adjoin hζ]
  letI : Algebra.IsIntegral ℚ ℚ̄ := by
    let a : Algebra ℚ ℚ̄ := @AlgebraicClosure.instAlgebra ℚ _ ℚ _ (Algebra.id ℚ)
    change @Algebra.IsIntegral ℚ ℚ̄ _ _ DivisionRing.toRatAlgebra
    rw [Subsingleton.elim (DivisionRing.toRatAlgebra : Algebra ℚ ℚ̄) a]
    letI := a
    infer_instance
  exact hζ.intermediateField_adjoin_isCyclotomicExtension ℚ

instance (m : ℕ) [NeZero m] : NumberField (rootsOfUnityField m) :=
  IsCyclotomicExtension.numberField {m} ℚ _

instance (m : ℕ) [NeZero m] : IsGalois ℚ (rootsOfUnityField m) :=
  IsCyclotomicExtension.isGalois {m} ℚ _

def cyclotomicMod (m : ℕ) [NeZero m] : Gal(ℚ̄/ℚ) →* (ZMod m)ˣ :=
  (IsCyclotomicExtension.Rat.galEquivZMod m (rootsOfUnityField m)).toMonoidHom.comp
    (AlgEquiv.restrictNormalHom (rootsOfUnityField m))

theorem cyclotomicMod_ker (m : ℕ) [NeZero m] :
    (cyclotomicMod m).ker = (rootsOfUnityField m).fixingSubgroup := by
  let e := IsCyclotomicExtension.Rat.galEquivZMod m (rootsOfUnityField m)
  let r : Gal(ℚ̄/ℚ) →* Gal((rootsOfUnityField m)/ℚ) :=
    AlgEquiv.restrictNormalHom (rootsOfUnityField m)
  have hker : r.ker = (rootsOfUnityField m).fixingSubgroup := by
    ext σ
    rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h x hx
      let y : rootsOfUnityField m := ⟨x, hx⟩
      have hy : ((r σ y : rootsOfUnityField m) : ℚ̄) = σ x :=
        σ.restrictNormal_commutes (rootsOfUnityField m) y
      rw [h] at hy
      exact hy.symm
    · intro h
      apply AlgEquiv.ext
      intro y
      exact Subtype.ext ((σ.restrictNormal_commutes (rootsOfUnityField m) y).trans (h y y.2))
  change (e.toMonoidHom.comp r).ker = _
  exact (MonoidHom.ker_comp_of_injective r e.toMonoidHom e.injective).trans hker

theorem isOpen_ker_cyclotomicMod (m : ℕ) [NeZero m] :
    IsOpen ((cyclotomicMod m).ker : Set Gal(ℚ̄/ℚ)) := by
  rw [cyclotomicMod_ker]
  exact (rootsOfUnityField m).fixingSubgroup_isOpen

theorem cyclotomicMod_apply_of_pow_eq {m : ℕ} [NeZero m] (σ : Gal(ℚ̄/ℚ))
    {x : ℚ̄} (hx : x ^ m = 1) :
    σ x = x ^ (cyclotomicMod m σ : ZMod m).val := by
  let y : rootsOfUnityField m := ⟨x, subset_adjoin ℚ {x : ℚ̄ | x ^ m = 1} hx⟩
  have hy : y ^ m = 1 := Subtype.ext hx
  have h := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq m (rootsOfUnityField m)
    (AlgEquiv.restrictNormalHom (rootsOfUnityField m) σ) hy
  calc
    σ x = (((AlgEquiv.restrictNormalHom (rootsOfUnityField m)) σ) y : ℚ̄) :=
      (σ.restrictNormal_commutes (rootsOfUnityField m) y).symm
    _ = _ := congrArg Subtype.val h

end GroundTheory.ProfCoh.CyclotomicLayer

#print axioms GroundTheory.ProfCoh.CyclotomicLayer.cyclotomicMod_apply_of_pow_eq
#print axioms GroundTheory.ProfCoh.CyclotomicLayer.isOpen_ker_cyclotomicMod
