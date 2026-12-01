import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicLayerGenerator

/-! Layers of the same prime-power degree over a field containing
the first principal roots are isomorphic over the base. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open UpperTheory.V.Kum UpperTheory.V.PropA

namespace UpperTheory.V.Tower

theorem cyclotomicLayer_eq_bot_of_has_roots
    {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (l n : ℕ) [Fact l.Prime] (hF : ∃ ζ : F, IsPrimitiveRoot ζ (l ^ n)) :
    Fn F Ω l n = ⊥ := by
  have h := cycZ_range_le_ker_redU l F Ω hF
  have hfix : cyclotomicFixingSubgroup F Ω l n = ⊤ := by
    rw [cyclotomicFixingSubgroup_eq_ker_cycMod, Subgroup.eq_top_iff']
    intro g
    exact h ⟨g, rfl⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup (Fn F Ω l n)]
  change IntermediateField.fixedField (cyclotomicFixingSubgroup F Ω l n) = ⊥
  rw [hfix, ← IntermediateField.fixingSubgroup_bot, InfiniteGalois.fixedField_fixingSubgroup]

theorem cyclotomicLayer_finrank
    {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (l n : ℕ) [Fact l.Prime] (hF : HasMuQ l F) :
    Module.finrank F (Fn F Ω l n) = l ^ (n - cZero l F) := by
  rcases le_total n (cZero l F) with h | h
  · rw [cyclotomicLayer_eq_bot_of_has_roots l n ((exists_primitiveRoot_iff_le_cZero l F n).mpr h),
      Nat.sub_eq_zero_of_le h, pow_zero]
    exact IntermediateField.finrank_bot
  · obtain ⟨g, -, hg, hroots⟩ := exists_cycZ_generator F Ω l hF
    have hdeg := (cyclotomicLayer_isLayer_at_depth hroots hg (n - cZero l F)).2
    change Module.finrank F (Fn F Ω l (cZero l F + (n - cZero l F))) =
      l ^ (n - cZero l F) at hdeg
    rwa [Nat.add_sub_cancel' h] at hdeg

theorem nonempty_cyclotomicLayer_algEquiv
    {F Ω E : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    [Field E] [Algebra F E] {l m : ℕ} [Fact l.Prime] (hF : HasMuQ l F)
    (hE : IsLayer l m F E) : Nonempty (E ≃ₐ[F] Fn F Ω l (cZero l F + m)) := by
  obtain ⟨⟨n, hn⟩, hdeg⟩ := hE
  letI : IsCyclotomicExtension {l ^ n} F E := hn
  letI : IsCyclotomicExtension {l ^ n} F (Fn F Ω l n) := (fnCyc F Ω l n).1
  let i : E ≃ₐ[F] Fn F Ω l n := IsCyclotomicExtension.algEquiv {l ^ n} F E _
  have h := i.toLinearEquiv.finrank_eq
  rw [hdeg, cyclotomicLayer_finrank l n hF] at h
  have hd : m = n - cZero l F := Nat.pow_right_injective (Fact.out : l.Prime).two_le h
  by_cases hcn : cZero l F ≤ n
  · rw [hd, Nat.add_sub_cancel' hcn]
    exact ⟨i⟩
  · have hc : n ≤ cZero l F := Nat.le_of_lt (Nat.lt_of_not_ge hcn)
    have hn0 := cyclotomicLayer_eq_bot_of_has_roots (F := F) (Ω := Ω) l n
      ((exists_primitiveRoot_iff_le_cZero l F n).mpr hc)
    have hcm := cyclotomicLayer_eq_bot_of_has_roots (F := F) (Ω := Ω) l (cZero l F + m)
      ((exists_primitiveRoot_iff_le_cZero l F _).mpr (by rw [hd, Nat.sub_eq_zero_of_le hc, add_zero]))
    exact ⟨i.trans (IntermediateField.equivOfEq (hn0.trans hcm.symm))⟩

end UpperTheory.V.Tower

#print axioms UpperTheory.V.Tower.nonempty_cyclotomicLayer_algEquiv
