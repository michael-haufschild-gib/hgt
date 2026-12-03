import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RationalCircleDoubleDual

/-! A faithful character of a finite group fills the torsion subgroup
of the rational circle of the same order. -/

namespace QZ

variable {A : Type*} [AddCommGroup A] [Finite A]

theorem exists_preimage_of_card_nsmul_eq_zero (χ : A →+ QZ) (hχ : Function.Injective χ)
    {x : QZ} (hx : Nat.card A • x = 0) : ∃ a, χ a = x := by
  let n := Nat.card A
  letI : NeZero n := ⟨Nat.card_pos.ne'⟩
  obtain ⟨c, hc⟩ := exists_factor_zmod_card χ
  have hc_inj : Function.Injective c := fun a b hab =>
    hχ ((DFunLike.congr_fun hc a).symm.trans
      ((congrArg (zmodToQZ n) hab).trans (DFunLike.congr_fun hc b)))
  have hle : Nat.card (ZMod n) ≤ Nat.card A := (Nat.card_zmod n).le
  obtain ⟨z, hz⟩ := (mem_range_zmodToQZ_iff n).2 hx
  obtain ⟨a, ha⟩ := (hc_inj.bijective_of_nat_card_le hle).2 z
  exact ⟨a, (DFunLike.congr_fun hc a).symm.trans ((congrArg (zmodToQZ n) ha).trans hz)⟩

end QZ

#print axioms QZ.exists_preimage_of_card_nsmul_eq_zero
