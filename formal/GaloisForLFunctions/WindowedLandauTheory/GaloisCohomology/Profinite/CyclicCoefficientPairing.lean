import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousBocksteinSequence

/-! A discrete representation killed by n admits the canonical scalar
pairing against the trivial ZMod n module. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory MonoidalCategory TensorProduct

universe u

attribute [local instance 2000] Rep.hV2

section ZModMul

variable {G : Type u} [Group G]

theorem nsmul_eq_zero_of_nonempty_addEquiv {n : ℕ} {D : Type*} [AddCommGroup D]
    (h : Nonempty (D ≃+ ZMod n)) (d : D) : n • d = 0 := by
  obtain ⟨e⟩ := h
  apply e.injective
  rw [map_nsmul, map_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem zsmul_eq_zsmul_of_intCast_eq {n : ℕ} {D : Type*} [AddCommGroup D]
    (hD : ∀ d : D, n • d = 0) {a b : ℤ} (h : (a : ZMod n) = b) (d : D) : a • d = b • d := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub b a n).1 h.symm
  have h0 : (a - b) • d = 0 := by
    rw [hc, mul_comm, mul_zsmul, natCast_zsmul, hD, zsmul_zero]
  rwa [sub_smul, sub_eq_zero] at h0

def zmodMulAddHom (n : ℕ) {D : Type*} [AddCommGroup D] (hD : ∀ d : D, n • d = 0) :
    ZMod n →+ D →+ D where
  toFun a :=
    { toFun := fun d => (ZMod.cast a : ℤ) • d
      map_zero' := zsmul_zero _
      map_add' := fun d d' => zsmul_add _ _ _ }
  map_zero' := by
    ext d
    simp
  map_add' a b := by
    ext d
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply, ← add_zsmul]
    exact zsmul_eq_zsmul_of_intCast_eq hD (by push_cast; simp) d

theorem zmodMulAddHom_apply (n : ℕ) {D : Type*} [AddCommGroup D] (hD : ∀ d : D, n • d = 0)
    (a : ZMod n) (d : D) : zmodMulAddHom n hD a d = (ZMod.cast a : ℤ) • d :=
  rfl

def bilinOfAddHom {k : Type*} [CommRing k] {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module k A] [Module k B] [Module k C] (f : A →+ B →+ C)
    (h₁ : ∀ (c : k) (a : A) (b : B), f (c • a) b = c • f a b)
    (h₂ : ∀ (c : k) (a : A) (b : B), f a (c • b) = c • f a b) : A →ₗ[k] B →ₗ[k] C :=
  LinearMap.mk₂ k (fun a b => f a b) (fun a a' b => by simp) h₁ (fun a b b' => by simp) h₂

def zmodMulPairing (n : ℕ) (D : Rep.{u} (ULift.{u} ℤ) G) (hD : ∀ d : D, n • d = 0) :
    zmodRep.{u} G n ⊗ D ⟶ D :=
  pairingHom
    (bilinOfAddHom ((zmodMulAddHom n hD).comp
      ((AddEquiv.ulift : ULift.{u} (ZMod n) ≃+ ZMod n).toAddMonoidHom.comp
        (AddMonoidHom.id (zmodRep.{u} G n))))
      (fun c a d => by
        obtain ⟨c⟩ := c
        have h : (ULift.up c : ULift.{u} ℤ) = ((c : ℤ) : ULift.{u} ℤ) := by
          ext
          simp
        rw [h, Int.cast_smul_eq_zsmul (ULift.{u} ℤ), Int.cast_smul_eq_zsmul (ULift.{u} ℤ),
          map_zsmul, AddMonoidHom.zsmul_apply])
      (fun c a d => by
        obtain ⟨c⟩ := c
        have h : (ULift.up c : ULift.{u} ℤ) = ((c : ℤ) : ULift.{u} ℤ) := by
          ext
          simp
        rw [h, Int.cast_smul_eq_zsmul (ULift.{u} ℤ), Int.cast_smul_eq_zsmul (ULift.{u} ℤ),
          map_zsmul]))
    fun σ a d => by
      change zmodMulAddHom n hD (ULift.down (a : ULift.{u} (ZMod n))) (D.ρ σ d) =
        D.ρ σ (zmodMulAddHom n hD (ULift.down (a : ULift.{u} (ZMod n))) d)
      rw [zmodMulAddHom_apply, zmodMulAddHom_apply, map_zsmul]

@[simp]
theorem zmodMulPairing_tmul (n : ℕ) (D : Rep.{u} (ULift.{u} ℤ) G) (hD : ∀ d : D, n • d = 0)
    (a : ZMod n) (d : D) :
    (zmodMulPairing n D hD).hom ((ULift.up a : zmodRep.{u} G n) ⊗ₜ[ULift.{u} ℤ] d :
      (zmodRep.{u} G n ⊗ D : Rep _ _)) = (ZMod.cast a : ℤ) • d :=
  by
    rw [zmodMulPairing, pairingHom_tmul]
    rfl

end ZModMul

end GroundTheory.ProfCoh
