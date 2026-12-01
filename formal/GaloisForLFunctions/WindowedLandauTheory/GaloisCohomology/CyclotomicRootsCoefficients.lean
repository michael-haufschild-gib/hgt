import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalTateDualityK

/-! The finite cyclotomic character represents the action on roots of unity in the p-adic algebraic closure. -/

open WindowedLandauTheory.ConjugateSelfDual WindowedLandauTheory.GaloisCohomology

namespace CompanionTheory.LocalTateOrthogonality.Gcoh

theorem cycKSpec : CycKSpec := by
  intro l _ K r σ ζ hζ
  exact cyclotomicCharacter.spec l (MulSemiringAction.toRingAut _ (PadicAlgCl l) σ) ζ hζ

theorem padic_rootsOfUnity_addEquiv (l : ℕ) [Fact l.Prime] (r : ℕ) :
    Nonempty (ZMod (l ^ r) ≃+ Additive (rootsOfUnity (l ^ r) (PadicAlgCl l))) := by
  letI : NeZero (l ^ r) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  letI : NeZero ((l ^ r : ℕ) : PadicAlgCl l) := ⟨Nat.cast_ne_zero.2 (NeZero.ne _)⟩
  have hcard : Nat.card (Multiplicative (ZMod (l ^ r))) =
      Nat.card (rootsOfUnity (l ^ r) (PadicAlgCl l)) := by
    rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, ZMod.card]
  exact ⟨(mulEquivOfCyclicCardEq hcard).toAdditive⟩

theorem exists_equivariant_padic_rootsOfUnity_addEquiv
    (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) (r : ℕ) :
    ∃ e : ZMod (l ^ r) ≃+ Additive (rootsOfUnity (l ^ r) (PadicAlgCl l)),
      ∀ (σ : GK l K) (a : ZMod (l ^ r)),
        e ((cycK l K r σ : ZMod (l ^ r)) * a) =
          Additive.ofMul (restrictRootsOfUnity σ (l ^ r) (e a).toMul) := by
  obtain ⟨e⟩ := padic_rootsOfUnity_addEquiv l r
  refine ⟨e, fun σ a => ?_⟩
  let x := (e a).toMul
  let b := (cycK l K r σ : ZMod (l ^ r))
  have hx : restrictRootsOfUnity σ (l ^ r) x = x ^ b.val := by
    apply Subtype.ext
    apply Units.ext
    rw [restrictRootsOfUnity_coe_apply, SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val]
    apply cycKSpec l K r σ
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 x.2, Units.val_one]
  have hmul : b * a = b.val • a := by rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
  change e (b * a) = Additive.ofMul (restrictRootsOfUnity σ (l ^ r) x)
  rw [hmul, map_nsmul, hx]
  rfl

end CompanionTheory.LocalTateOrthogonality.Gcoh

#print axioms CompanionTheory.LocalTateOrthogonality.Gcoh.cycKSpec
#print axioms CompanionTheory.LocalTateOrthogonality.Gcoh.padic_rootsOfUnity_addEquiv
#print axioms CompanionTheory.LocalTateOrthogonality.Gcoh.exists_equivariant_padic_rootsOfUnity_addEquiv
