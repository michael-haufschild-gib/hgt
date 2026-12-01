import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.ClassGroupEquivIdeal
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.RepresentationTheory.Basic

/-! Automorphisms act on class groups through their action on
integral ideals. The cyclotomic action used in the Stickelberger
element sends a residue unit to the inverse power automorphism. -/

noncomputable section

open NumberField
open scoped nonZeroDivisors

namespace UpperTheory.V.Kum

def clMap {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (f : K ≃+* L) : ClassGroup (𝓞 K) →* ClassGroup (𝓞 L) :=
  (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv f)).toMonoidHom

theorem class_map_mk0 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (f : K ≃+* L) (I : (Ideal (𝓞 K))⁰) :
    clMap f (ClassGroup.mk0 I) =
      ClassGroup.mk0 (ClassGroup.mapNonzeroIdeal (RingOfIntegers.mapRingEquiv f) I) :=
  ClassGroup.mulEquiv_mk0 _ _

end UpperTheory.V.Kum

namespace UpperTheory.V.Stick

open UpperTheory.V.Kum

theorem clMap_refl (K : Type) [Field K] [NumberField K] (c : ClassGroup (𝓞 K)) :
    clMap (RingEquiv.refl K) c = c := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  rw [class_map_mk0]
  congr 1
  apply Subtype.ext
  change Ideal.map (RingOfIntegers.mapRingEquiv (RingEquiv.refl K)) I.val = I.val
  have he : RingOfIntegers.mapRingEquiv (RingEquiv.refl K) = RingEquiv.refl (𝓞 K) :=
    RingEquiv.ext fun x => Subtype.ext rfl
  rw [he]
  exact Ideal.map_id I.val

theorem clMap_trans {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field M] [NumberField M] (f : K ≃+* L) (g : L ≃+* M) (c : ClassGroup (𝓞 K)) :
    clMap (f.trans g) c = clMap g (clMap f c) := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  rw [class_map_mk0, class_map_mk0, class_map_mk0]
  congr 1
  apply Subtype.ext
  change Ideal.map (RingOfIntegers.mapRingEquiv (f.trans g)) I.val =
    Ideal.map (RingOfIntegers.mapRingEquiv g) (Ideal.map (RingOfIntegers.mapRingEquiv f) I.val)
  exact (Ideal.map_map (RingOfIntegers.mapRingEquiv f).toRingHom
    (RingOfIntegers.mapRingEquiv g).toRingHom).symm

def clRep (K : Type) [Field K] [NumberField K] :
    Representation ℤ (K ≃ₐ[ℚ] K) (Additive (ClassGroup (𝓞 K))) where
  toFun σ := (MonoidHom.toAdditive (clMap σ.toRingEquiv)).toIntLinearMap
  map_one' := LinearMap.ext fun c => congrArg Additive.ofMul (clMap_refl K c.toMul)
  map_mul' σ τ := LinearMap.ext fun c =>
    congrArg Additive.ofMul (clMap_trans τ.toRingEquiv σ.toRingEquiv c.toMul)

theorem clRep_apply (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (c : ClassGroup (𝓞 K)) :
    clRep K σ (Additive.ofMul c) = Additive.ofMul (clMap σ.toRingEquiv c) :=
  rfl

variable (M : ℕ) [NeZero M] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]

def sg : (ZMod M)ˣ ≃* (K ≃ₐ[ℚ] K) :=
  (IsCyclotomicExtension.Rat.galEquivZMod M K).symm

theorem sg_apply (b : (ZMod M)ˣ) {x : K} (hx : x ^ M = 1) :
    sg M K b x = x ^ (b : ZMod M).val := by
  rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq M K _ hx, sg, MulEquiv.apply_symm_apply]

end UpperTheory.V.Stick

namespace UpperTheory.V.FW

open UpperTheory.V.Kum UpperTheory.V.Stick

abbrev Cl (L : Type) [Field L] [NumberField L] := ClassGroup (𝓞 L)

variable (M : ℕ) [NeZero M] (L : Type) [Field L] [NumberField L] [IsCyclotomicExtension {M} ℚ L]

def clA (t : (ZMod M)ˣ) : Cl L →* Cl L := clMap (sg M L t)⁻¹.toRingEquiv

def cycRep : Representation ℤ (ZMod M)ˣ (Additive (Cl L)) :=
  (clRep L).comp ((sg M L).toMonoidHom.comp invMonoidHom)

theorem cycRep_apply (t : (ZMod M)ˣ) (x : Cl L) :
    cycRep M L t (Additive.ofMul x) = Additive.ofMul (clA M L t x) := by
  rw [cycRep, MonoidHom.comp_apply, MonoidHom.comp_apply, invMonoidHom_apply,
    MulEquiv.coe_toMonoidHom, map_inv, clRep_apply]
  rfl

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.cycRep_apply
