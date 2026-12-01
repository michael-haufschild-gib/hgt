import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.FiniteZModModuleDual

/-! Finite perfect pairings over ZMod transport along additive equivalences and remain perfect on transposition. -/

namespace CompanionTheory.LocalTateOrthogonality.Gcoh

variable {n : ℕ}

theorem bij_transport {X Y Z X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module (ZMod n) X] [Module (ZMod n) Y] [Module (ZMod n) Z] [AddCommGroup X'] [AddCommGroup Y']
    (c : X →ₗ[ZMod n] Y →ₗ[ZMod n] Z) (β : X' →+ Y' →+ ZMod n) (eX : X ≃+ X') (eY : Y ≃+ Y')
    (τ : Z ≃+ ZMod n) (h : ∀ x y, τ (c x y) = β (eX x) (eY y)) (hβ : Function.Bijective β) :
    Function.Bijective c := by
  refine ⟨fun x₁ x₂ hx => ?_, fun φ => ?_⟩
  · refine eX.injective (hβ.1 (AddMonoidHom.ext fun y' => ?_))
    obtain ⟨y, rfl⟩ := eY.surjective y'
    rw [← h, ← h, hx]
  · obtain ⟨x', hx'⟩ := hβ.2
      (τ.toAddMonoidHom.comp (φ.toAddMonoidHom.comp eY.symm.toAddMonoidHom))
    obtain ⟨x, rfl⟩ := eX.surjective x'
    refine ⟨x, LinearMap.ext fun y => τ.injective ?_⟩
    rw [h, hx']
    simp

theorem bij_flip [NeZero n] {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module (ZMod n) X] [Module (ZMod n) Y] [Module (ZMod n) Z] [Finite Y]
    (c : X →ₗ[ZMod n] Y →ₗ[ZMod n] Z) (τ : Z ≃+ ZMod n)
    (hc : Function.Bijective c) : Function.Bijective c.flip := by
  let e : Z ≃ₗ[ZMod n] ZMod n :=
    { τ with map_smul' := fun r z => (τ.toAddMonoidHom.toZModLinearMap n).map_smul r z }
  letI : Finite Z := Finite.of_injective e e.injective
  letI : Finite (Y →ₗ[ZMod n] Z) := DFunLike.finite _
  letI : Finite X := Finite.of_injective c hc.injective
  letI : Finite (X →ₗ[ZMod n] Z) := DFunLike.finite _

  have hcard (A : Type) [AddCommGroup A] [Module (ZMod n) A] [Finite A] :
      Nat.card (A →ₗ[ZMod n] Z) = Nat.card A :=
    (Nat.card_congr (LinearEquiv.congrRight e).toEquiv).trans (GlobalTheory.ZModDual.card_dual_eq n A)
  have hinj : Function.Injective c.flip := by
    intro y₁ y₂ hy
    by_contra hne
    obtain ⟨χ, hχ⟩ := AddChar.exists_apply_ne_zero.2 (sub_ne_zero.2 hne)
    obtain ⟨φ, hφ⟩ := (GlobalTheory.ZModDual.stdAddChar_comp_bijective n Y).2 χ
    obtain ⟨x, hx⟩ := hc.surjective ((τ.symm.toAddMonoidHom.comp φ.toAddMonoidHom).toZModLinearMap n)
    have hval : c x y₁ = c x y₂ := DFunLike.congr_fun hy x
    have hz : c x (y₁ - y₂) = 0 := by rw [map_sub, hval, sub_self]
    have h := DFunLike.congr_fun hx (y₁ - y₂)
    change c x (y₁ - y₂) = τ.symm (φ (y₁ - y₂)) at h
    have hφ0 : φ (y₁ - y₂) = 0 := τ.symm.injective (by rw [← h, hz, map_zero])
    apply hχ
    rw [← hφ]
    change ZMod.stdAddChar (φ (y₁ - y₂)) = 1
    rw [hφ0, AddChar.map_zero_eq_one]
  refine hinj.bijective_of_nat_card_le ?_
  calc Nat.card (X →ₗ[ZMod n] Z) = Nat.card X := hcard X
    _ = Nat.card (Y →ₗ[ZMod n] Z) := Nat.card_congr (Equiv.ofBijective c hc)
    _ ≤ Nat.card Y := (hcard Y).le

end CompanionTheory.LocalTateOrthogonality.Gcoh

#print axioms CompanionTheory.LocalTateOrthogonality.Gcoh.bij_transport
#print axioms CompanionTheory.LocalTateOrthogonality.Gcoh.bij_flip
