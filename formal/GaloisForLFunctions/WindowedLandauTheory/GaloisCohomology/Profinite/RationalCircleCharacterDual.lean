import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.FiniteZModModuleDual
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RationalCircleTorsionCoordinates

/-! Rational circle characters of a group killed by n factor through the
cyclic n-torsion subgroup. Divisibility extends characters along injections. -/

namespace QZ

noncomputable section

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem exists_comp_eq_of_injective (i : A →+ B) (hi : Function.Injective i) (f : A →+ QZ) :
    ∃ g : B →+ QZ, g.comp i = f := by
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
    i hi (toAddCircle.toAddMonoidHom.comp f)
  refine ⟨toAddCircle.symm.toAddMonoidHom.comp g, AddMonoidHom.ext fun a => ?_⟩
  change toAddCircle.symm (g (i a)) = f a
  rw [show g (i a) = toAddCircle (f a) from DFunLike.congr_fun hg a, AddEquiv.symm_apply_apply]

theorem exists_comp_eq_of_ker_le (h : A →+ B) (χ : A →+ QZ) (hχ : h.ker ≤ χ.ker) :
    ∃ ψ : B →+ QZ, ψ.comp h = χ := by
  let χ₀ : h.range →+ QZ := (QuotientAddGroup.lift h.ker χ hχ).comp
    (QuotientAddGroup.quotientKerEquivRange h).symm.toAddMonoidHom
  obtain ⟨ψ, hψ⟩ := exists_comp_eq_of_injective h.range.subtype h.range.subtype_injective χ₀
  refine ⟨ψ, AddMonoidHom.ext fun a => ?_⟩
  have ha : (QuotientAddGroup.quotientKerEquivRange h).symm ⟨h a, a, rfl⟩ =
      (a : A ⧸ h.ker) := by rw [AddEquiv.symm_apply_eq]; rfl
  have he := DFunLike.congr_fun hψ ⟨h a, a, rfl⟩
  simpa only [AddMonoidHom.coe_comp, Function.comp_apply, AddSubgroup.coe_subtype, χ₀,
    AddEquiv.coe_toAddMonoidHom, ha, QuotientAddGroup.lift_mk] using he

def addMonoidHomEquivZMod (n : ℕ) [NeZero n] (hA : ∀ a : A, n • a = 0) :
    (A →+ ZMod n) ≃+ (A →+ QZ) where
  toFun f := (zmodToQZ n).comp f
  invFun g := (zmodTorsionEquiv (Nat.pos_of_ne_zero (NeZero.ne n))).symm.toAddMonoidHom.comp
    (g.codRestrict (torsionAt n) fun a => by rw [mem_torsionAt_iff, ← map_nsmul, hA, map_zero])
  left_inv f := AddMonoidHom.ext fun a => (zmodTorsionEquiv (Nat.pos_of_ne_zero (NeZero.ne n))).symm_apply_apply (f a)
  right_inv g := AddMonoidHom.ext fun a =>
    congrArg Subtype.val ((zmodTorsionEquiv (Nat.pos_of_ne_zero (NeZero.ne n))).apply_symm_apply
      (⟨g a, by rw [mem_torsionAt_iff, ← map_nsmul, hA, map_zero]⟩ : torsionAt n))
  map_add' f g := AddMonoidHom.ext fun a => map_add (zmodToQZ n) (f a) (g a)

theorem card_hom [Finite A] : Nat.card (A →+ QZ) = Nat.card A := by
  let n := Nat.card A
  letI : NeZero n := ⟨Nat.card_pos.ne'⟩
  have hA (a : A) : n • a = 0 := by
    exact (addOrderOf_dvd_iff_nsmul_eq_zero).1 (addOrderOf_dvd_natCard a)
  letI : Module (ZMod n) A := AddCommGroup.zmodModule hA
  calc
    Nat.card (A →+ QZ) = Nat.card (A →+ ZMod n) := Nat.card_congr (addMonoidHomEquivZMod n hA).symm.toEquiv
    _ = Nat.card (Module.Dual (ZMod n) A) := Nat.card_congr (AddMonoidHom.toZModLinearMapEquiv n).toEquiv
    _ = Nat.card A := GlobalTheory.ZModDual.card_dual_eq n A

end

end QZ

#print axioms QZ.exists_comp_eq_of_injective
#print axioms QZ.card_hom
