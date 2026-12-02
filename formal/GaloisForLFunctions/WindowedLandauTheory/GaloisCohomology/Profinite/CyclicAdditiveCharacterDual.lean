import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RationalCircleCharacterDual

/-! Characters into a cyclic coefficient ring separate points and extend
across injections of groups killed by the same exponent. -/

namespace GroundTheory.ProfCoh

open Function

variable {n : ℕ} [NeZero n]

theorem zmod_exists_comp_eq_of_ker_le {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (hC : ∀ c : C, n • c = 0) (h : B →+ C) (χ : B →+ ZMod n) (hχ : h.ker ≤ χ.ker) :
    ∃ ψ : C →+ ZMod n, ψ.comp h = χ := by
  obtain ⟨ψ, hψ⟩ := QZ.exists_comp_eq_of_ker_le h ((QZ.zmodToQZ n).comp χ) fun b hb => by
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, (AddMonoidHom.mem_ker.1 (hχ hb)), map_zero]
  let e := QZ.addMonoidHomEquivZMod n hC
  refine ⟨e.symm ψ, AddMonoidHom.ext fun b => QZ.zmodToQZ_injective n ?_⟩
  exact (DFunLike.congr_fun (e.apply_symm_apply ψ) (h b)).trans (DFunLike.congr_fun hψ b)

theorem zmod_exists_apply_ne_zero {A : Type*} [AddCommGroup A] [Finite A] (hA : ∀ a : A, n • a = 0)
    {a : A} (ha : a ≠ 0) : ∃ χ : A →+ ZMod n, χ a ≠ 0 := by
  letI : Module (ZMod n) A := AddCommGroup.zmodModule hA
  obtain ⟨χ, hχ⟩ := AddChar.exists_apply_ne_zero.2 ha
  obtain ⟨f, rfl⟩ := (GlobalTheory.ZModDual.stdAddChar_comp_bijective n A).2 χ
  exact ⟨f.toAddMonoidHom, fun h => hχ (by
    change ZMod.stdAddChar (f a) = 1
    exact (congrArg ZMod.stdAddChar h).trans (AddChar.map_zero_eq_one _))⟩

instance finite_addMonoidHom_zmod {A : Type*} [AddCommGroup A] [Finite A] :
    Finite (A →+ ZMod n) := DFunLike.finite _

theorem card_addMonoidHom_zmod_le {A : Type*} [AddCommGroup A] [Finite A] :
    Nat.card (A →+ ZMod n) ≤ Nat.card A := by
  letI : Finite (A →+ QZ) := Nat.finite_of_card_ne_zero (QZ.card_hom.trans_ne Nat.card_pos.ne')
  rw [← QZ.card_hom (A := A)]
  exact Nat.card_le_card_of_injective (fun f : A →+ ZMod n => (QZ.zmodToQZ n).comp f)
    (fun _ _ h => AddMonoidHom.ext fun a => QZ.zmodToQZ_injective n (DFunLike.congr_fun h a))

theorem bijective_of_bijective_flip {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Finite X] (hX : ∀ x : X, n • x = 0) (β : X →+ Y →+ Z) (t : Z →+ ZMod n)
    (h : Bijective fun y : Y => t.comp (β.flip y)) : Bijective fun x : X => t.comp (β x) := by
  let ψ : Y →+ (X →+ ZMod n) :=
    { toFun := fun y => t.comp (β.flip y)
      map_zero' := by ext; simp
      map_add' := fun y y' => by ext; simp }
  let φ : X →+ (Y →+ ZMod n) :=
    { toFun := fun x => t.comp (β x)
      map_zero' := by ext; simp
      map_add' := fun x x' => by ext; simp }
  let e : Y ≃+ (X →+ ZMod n) := AddEquiv.ofBijective ψ h
  let e' : (Y →+ ZMod n) ≃ ((X →+ ZMod n) →+ ZMod n) :=
    { toFun := fun f => f.comp e.symm.toAddMonoidHom
      invFun := fun g => g.comp e.toAddMonoidHom
      left_inv := fun f => by ext; simp
      right_inv := fun g => by ext; simp }
  have : Finite (Y →+ ZMod n) := Finite.of_equiv _ e'.symm
  have hinj : Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    obtain ⟨χ, hχ⟩ := zmod_exists_apply_ne_zero hX hne
    obtain ⟨y, hy⟩ := h.2 χ
    apply hχ
    rw [← hy]
    exact DFunLike.congr_fun hx y
  refine hinj.bijective_of_nat_card_le ?_
  calc Nat.card (Y →+ ZMod n) = Nat.card ((X →+ ZMod n) →+ ZMod n) := Nat.card_congr e'
    _ ≤ Nat.card (X →+ ZMod n) := card_addMonoidHom_zmod_le
    _ ≤ Nat.card X := card_addMonoidHom_zmod_le

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.zmod_exists_comp_eq_of_ker_le
#print axioms GroundTheory.ProfCoh.bijective_of_bijective_flip
