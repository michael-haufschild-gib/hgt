import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IdeleClassExtensionInjectivity
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IdeleExtensionComposition

/-! Scalar extension along a number-field isomorphism gives multiplicative equivalences on ideles and idele classes. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open NumberField

variable {K L M : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]

namespace IdeleGroup

@[simp]
theorem extension_self (x : IdeleGroup K) : extension K K x = x :=
  extension_injective (extension_comp (K := K) (L := K) (M := K) x)

def equivOfRingEquiv (e : K ≃+* L) : IdeleGroup K ≃* IdeleGroup L where
  toFun := @extension K L _ _ _ _ e.toRingHom.toAlgebra
  invFun := @extension L K _ _ _ _ e.symm.toRingHom.toAlgebra
  left_inv x := by
    letI a := e.toRingHom.toAlgebra
    letI b := e.symm.toRingHom.toAlgebra
    letI : IsScalarTower K L K := IsScalarTower.of_algebraMap_eq fun y => (e.symm_apply_apply y).symm
    exact (extension_comp (K := K) (L := L) (M := K) x).trans (extension_self x)
  right_inv x := by
    letI a := e.symm.toRingHom.toAlgebra
    letI b := e.toRingHom.toAlgebra
    letI : IsScalarTower L K L := IsScalarTower.of_algebraMap_eq fun y => (e.apply_symm_apply y).symm
    exact (extension_comp (K := L) (L := K) (M := L) x).trans (extension_self x)
  map_mul' := (@extension K L _ _ _ _ e.toRingHom.toAlgebra).map_mul

theorem equivOfRingEquiv_trans (e : K ≃+* L) (f : L ≃+* M) (x : IdeleGroup K) :
    equivOfRingEquiv f (equivOfRingEquiv e x) = equivOfRingEquiv (e.trans f) x := by
  letI := e.toRingHom.toAlgebra
  letI := f.toRingHom.toAlgebra
  letI := (e.trans f).toRingHom.toAlgebra
  letI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact extension_comp x

@[simp]
theorem equivOfRingEquiv_refl (x : IdeleGroup K) :
    equivOfRingEquiv (RingEquiv.refl K) x = x :=
  extension_self x

theorem equivOfRingEquiv_diagonal (e : K ≃+* L) (x : Kˣ) :
    equivOfRingEquiv e (diagonal K x) = diagonal L (Units.map e.toMonoidHom x) :=
  @extension_diagonal K L _ _ _ _ e.toRingHom.toAlgebra x

theorem equivOfRingEquiv_extension {K' L' : Type*} [Field K'] [NumberField K']
    [Field L'] [NumberField L'] [Algebra K L] [Algebra K' L'] (e : K ≃+* K') (f : L ≃+* L')
    (h : ∀ a : K, algebraMap K' L' (e a) = f (algebraMap K L a)) (x : IdeleGroup K) :
    equivOfRingEquiv f (extension K L x) = extension K' L' (equivOfRingEquiv e x) := by
  letI := e.toRingHom.toAlgebra
  letI := f.toRingHom.toAlgebra
  letI := (f.toRingHom.comp (algebraMap K L)).toAlgebra
  letI : IsScalarTower K L L' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower K K' L' := IsScalarTower.of_algebraMap_eq fun a => (h a).symm
  exact (extension_comp (K := K) (L := L) (M := L') x).trans
    (extension_comp (K := K) (L := K') (M := L') x).symm

end IdeleGroup

namespace IdeleClassGroup

private theorem map_diagonal_range (e : K ≃+* L) :
    (IdeleGroup.diagonal K).range.map (IdeleGroup.equivOfRingEquiv e).toMonoidHom =
      (IdeleGroup.diagonal L).range := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨Units.map e.toMonoidHom y, (IdeleGroup.equivOfRingEquiv_diagonal e y).symm⟩
  · rintro ⟨y, rfl⟩
    let z := Units.map e.symm.toMonoidHom y
    refine ⟨IdeleGroup.diagonal K z, ⟨z, rfl⟩, ?_⟩
    rw [MulEquiv.coe_toMonoidHom, IdeleGroup.equivOfRingEquiv_diagonal]
    congr 1
    exact Units.ext (e.apply_symm_apply (y : L))

def equivOfRingEquiv (e : K ≃+* L) : IdeleClassGroup K ≃* IdeleClassGroup L :=
  QuotientGroup.congr _ _ (IdeleGroup.equivOfRingEquiv e) (map_diagonal_range e)

theorem equivOfRingEquiv_mk (e : K ≃+* L) (x : IdeleGroup K) :
    equivOfRingEquiv e (mk K x) = mk L (IdeleGroup.equivOfRingEquiv e x) :=
  rfl

theorem equivOfRingEquiv_trans (e : K ≃+* L) (f : L ≃+* M) (x : IdeleClassGroup K) :
    equivOfRingEquiv f (equivOfRingEquiv e x) = equivOfRingEquiv (e.trans f) x := by
  obtain ⟨x, rfl⟩ := mk_surjective K x
  simp only [equivOfRingEquiv_mk, IdeleGroup.equivOfRingEquiv_trans]

@[simp]
theorem equivOfRingEquiv_refl (x : IdeleClassGroup K) :
    equivOfRingEquiv (RingEquiv.refl K) x = x := by
  obtain ⟨x, rfl⟩ := mk_surjective K x
  rw [equivOfRingEquiv_mk, IdeleGroup.equivOfRingEquiv_refl]

theorem equivOfRingEquiv_extension {K' L' : Type*} [Field K'] [NumberField K']
    [Field L'] [NumberField L'] [Algebra K L] [Algebra K' L'] (e : K ≃+* K') (f : L ≃+* L')
    (h : ∀ a : K, algebraMap K' L' (e a) = f (algebraMap K L a)) (x : IdeleClassGroup K) :
    equivOfRingEquiv f (extension K L x) = extension K' L' (equivOfRingEquiv e x) := by
  obtain ⟨x, rfl⟩ := mk_surjective K x
  simp only [equivOfRingEquiv_mk, extension_mk, IdeleGroup.equivOfRingEquiv_extension e f h]

end IdeleClassGroup

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.IdeleClassGroup.equivOfRingEquiv_extension
