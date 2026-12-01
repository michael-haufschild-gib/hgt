import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleCoefficientScalarExtension
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleLocalLifting
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-! For reduction from ZMod Q to ZMod q, the change-of-coefficients map
is locally surjective and its local kernel consists of multiples of q. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct Pointwise ChangeOfRings

namespace GlobalTheory.EtC

private theorem uliftHom_surjective {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Surjective φ) : Function.Surjective (uliftHom φ) := by
  intro s
  obtain ⟨r, hr⟩ := hφ s.down
  exact ⟨ULift.up r, ULift.ext _ _ hr⟩

private theorem unit_surjective {R S : Type 1} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (N : ModuleCat.{1} R) :
    Function.Surjective ((ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).unit.app N) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero ((ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).unit.app N).hom⟩
  | tmul s m =>
    obtain ⟨r, rfl⟩ := hf s
    refine ⟨r • m, ?_⟩
    letI : Algebra R S := f.toAlgebra
    change (1 : S) ⊗ₜ[R] (r • m) = f r ⊗ₜ[R] m
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    change (f r * 1) ⊗ₜ[R] m = f r ⊗ₜ[R] m
    rw [mul_one]
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    exact (map_add ((ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).unit.app N).hom a b).trans
      (congrArg₂ (· + ·) ha hb)

private theorem zmod_reduction_ker {Q q : ℕ} [NeZero Q] (hq : q ∣ Q) :
    RingHom.ker (uliftHom (ZMod.castHom hq (ZMod q))) =
      Ideal.span {(q : ULift.{1} (ZMod Q))} := by
  ext r
  have hr : ((r.down.val : ℕ) : ULift.{1} (ZMod Q)) = r :=
    ULift.ext _ _ (ZMod.natCast_zmod_val r.down)
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ULift.{1} (ZMod Q)) = r := ⟨r.down.val, hr⟩
  rw [RingHom.mem_ker, map_natCast, Ideal.mem_span_singleton]
  constructor
  · intro h
    have hn : q ∣ n := (ZMod.natCast_eq_zero_iff _ _).mp (congrArg ULift.down h)
    obtain ⟨k, rfl⟩ := hn
    exact ⟨k, by push_cast; rfl⟩
  · rintro ⟨k, hk⟩
    apply ULift.down_injective
    change (n : ZMod q) = 0
    have he := congrArg (uliftHom (ZMod.castHom hq (ZMod q))) hk
    rw [map_mul, map_natCast, map_natCast] at he
    have hzero : (q : ULift.{1} (ZMod q)) = 0 := ULift.ext _ _ (by simp)
    rw [hzero, zero_mul] at he
    exact congrArg ULift.down he

private theorem unit_eq_zero_dvd {Q q : ℕ} [NeZero Q] (hq : q ∣ Q)
    (N : ModuleCat.{1} (ULift.{1} (ZMod Q))) (x : N)
    (hx : (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (uliftHom (ZMod.castHom hq (ZMod q)))).unit.app N x = 0) :
    ∃ y : N, x = q • y := by
  let R := ULift.{1} (ZMod Q)
  let S := ULift.{1} (ZMod q)
  let f : R →+* S := uliftHom (ZMod.castHom hq (ZMod q))
  letI : Algebra R S := f.toAlgebra
  let I : Ideal R := RingHom.ker f
  let e := f.quotientKerEquivOfSurjective (uliftHom_surjective _ (ZMod.ringHom_surjective _))
  let e' : (R ⧸ I) ≃ₗ[R] S :=
    { e.toAddEquiv with
      map_smul' := fun r a => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        change e (Ideal.Quotient.mk I (r * a)) = f r * e (Ideal.Quotient.mk I a)
        rw [RingHom.quotientKerEquivOfSurjective_apply_mk, map_mul]
        rfl }
  let E := TensorProduct.comm R S N ≪≫ₗ TensorProduct.congr (LinearEquiv.refl R N) e'.symm ≪≫ₗ
    TensorProduct.tensorQuotEquivQuotSMul N I
  change (1 : S) ⊗ₜ[R] x = 0 at hx
  have hz := congrArg E hx
  rw [map_zero] at hz
  simp only [E, LinearEquiv.trans_apply, TensorProduct.comm_tmul, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply] at hz
  change TensorProduct.tensorQuotEquivQuotSMul N I (x ⊗ₜ[R] e'.symm 1) = 0 at hz
  have he : e'.symm 1 = Ideal.Quotient.mk I 1 := by
    apply e'.injective
    rw [LinearEquiv.apply_symm_apply]
    change 1 = e (Ideal.Quotient.mk I 1)
    rw [RingHom.quotientKerEquivOfSurjective_apply_mk, map_one]
  rw [he, TensorProduct.tensorQuotEquivQuotSMul_tmul_mk, one_smul,
    Submodule.Quotient.mk_eq_zero, show I = Ideal.span {(q : R)} from zmod_reduction_ker hq,
    Submodule.ideal_span_singleton_smul] at hz
  obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists x (q : R) ⊤).mp hz
  exact ⟨y, hy.symm.trans (Nat.cast_smul_eq_nsmul R q y)⟩

theorem extSh_sec_locally_surjective {Q q : ℕ} [NeZero Q] (hq : q ∣ Q)
    (F : Shv (ZMod Q)) (U : Scheme.{0}) (y : Sec ((extSh (ZMod.castHom hq (ZMod q))).obj F) U) :
    Loc U fun V g => ∃ x : Sec F V, extSh.sec (ZMod.castHom hq (ZMod q)) F V x = Sec.res g y := by
  let φ := ZMod.castHom hq (ZMod q)
  let P := F.obj ⋙ ModuleCat.extendScalars.{1,1,1} (uliftHom φ)
  refine (toSheafify_locally_lifts P U y).imp fun V g ⟨z, hz⟩ => ?_
  obtain ⟨x, rfl⟩ := unit_surjective (uliftHom φ) (uliftHom_surjective φ
    (ZMod.ringHom_surjective φ)) (F.obj.obj (op V)) z
  exact ⟨x, hz⟩

theorem extSh_sec_eq_zero_loc {Q q : ℕ} [NeZero Q] (hq : q ∣ Q) (F : Shv (ZMod Q))
    (U : Scheme.{0}) (x : Sec F U)
    (hx : extSh.sec (ZMod.castHom hq (ZMod q)) F U x = 0) :
    Loc U fun V g => ∃ y : Sec F V, Sec.res g x = q • y := by
  let φ := ZMod.castHom hq (ZMod q)
  let P := F.obj ⋙ ModuleCat.extendScalars.{1,1,1} (uliftHom φ)
  let unit := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (uliftHom φ)).unit
  refine (toSheafify_locally_zero P U (unit.app (F.obj.obj (op U)) x) hx).imp fun V g hg => ?_
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (unit.naturality (F.obj.map g.op))) x
  exact unit_eq_zero_dvd hq (F.obj.obj (op V)) (Sec.res g x) (h.trans hg)

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.extSh_sec_locally_surjective
#print axioms GlobalTheory.EtC.extSh_sec_eq_zero_loc
