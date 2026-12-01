import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.SelmerIdealClassConjugation
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.TorsionPowerClassBound
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.InvolutionTorsionIndex

/-! Each fibre of the ideal-class map on odd minus Kummer classes
injects into the image of the roots of unity in power classes. -/

noncomputable section

open NumberField GlobalTheory.Kummer UpperTheory.V.FW

namespace UpperTheory.V.Kum

theorem card_of_minus_selmer_radicals (K : Type) [Field K] [NumberField K] [IsCMField K]
    {n : ℕ} (hn : Odd n) {X : Type} (a : X → idealPowerSelmer K n)
    (ha : Function.Injective (fun x => ((a x).val : PowerClasses K n)))
    (hminus : ∀ x, (a x).val * cmConjUnit K (a x).val ∈ (powMonoidHom n : Kˣ →* Kˣ).range) :
    Nat.card X ≤ n * Nat.card (minK (clMap (IsCMField.complexConj K).toRingEquiv) ⊓
      torK (ClassGroup (𝓞 K)) n : Subgroup (ClassGroup (𝓞 K))) := by
  classical
  let C := minK (clMap (IsCMField.complexConj K).toRingEquiv) ⊓ torK (ClassGroup (𝓞 K)) n
  let c (x : X) : C := ⟨selmerIdealClass K hn.pos.ne' (a x),
    ⟨(mul_comm _ _).trans (selmerIdealClass_mul_conj_eq_one K hn.pos.ne' (a x) (hminus x)),
      selmerIdealClass_pow_eq_one K hn.pos.ne' (a x)⟩⟩
  let y (x : X) : Set.range c := ⟨c x, ⟨x, rfl⟩⟩
  have hr (b : Set.range c) : c b.2.choose = b.val := b.2.choose_spec
  let d (x : X) : idealPowerSelmer K n := a x / a (y x).2.choose
  have hclass (x : X) : selmerIdealClass K hn.pos.ne' (d x) = 1 := by
    change selmerIdealClass K hn.pos.ne' (a x / a (y x).2.choose) = 1
    rw [map_div, div_eq_one]
    exact congrArg (fun z : C => z.val) (hr (y x)).symm
  have hnorm (x : X) : (d x).val * cmConjUnit K (d x).val ∈ (powMonoidHom n : Kˣ →* Kˣ).range := by
    change ((a x).val / (a (y x).2.choose).val) * cmConjUnit K
      ((a x).val / (a (y x).2.choose).val) ∈ _
    rw [map_div, div_mul_div_comm]
    exact Subgroup.div_mem _ (hminus x) (hminus (y x).2.choose)
  let b (x : X) : torsionPowerClasses K n :=
    ⟨(d x).val, powerClass_mem_torsionImage_of_mem_sup K
      (selmer_minus_kernel_torsion K hn (d x) (hclass x) (hnorm x))⟩
  let f (x : X) : C × torsionPowerClasses K n := (c x, b x)
  have hf : Function.Injective f := by
    intro x x' h
    have he : y x = y x' := Subtype.ext (congrArg Prod.fst h)
    have hb := congrArg (fun z : C × torsionPowerClasses K n => z.2.val) h
    let q := QuotientGroup.mk' ((powMonoidHom n : Kˣ →* Kˣ).range)
    change q ((a x).val / (a (y x).2.choose).val) =
      q ((a x').val / (a (y x').2.choose).val) at hb
    rw [he, map_div, map_div, div_left_inj] at hb
    exact ha hb
  have hcard := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod] at hcard
  exact hcard.trans (by
    rw [mul_comm n]
    exact Nat.mul_le_mul_left _ (card_torsionPowerClasses_le K hn.pos.ne'))

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.card_of_minus_selmer_radicals
