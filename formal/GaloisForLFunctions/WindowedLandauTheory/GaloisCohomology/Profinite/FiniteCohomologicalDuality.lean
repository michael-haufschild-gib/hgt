import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteDualityDevissage
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CohomologyBidualCup

/-! Transposition and finite biduality turn injective evaluation cups
into perfect pairings in complementary degrees. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory

universe u

attribute [local instance 2000] Rep.hV2

private theorem bijective_pairing_of_injective_both {n : ℕ} [NeZero n] {X Y : Type*}
    [AddCommGroup X] [AddCommGroup Y] [Finite X] [Finite Y] (β : X →+ Y →+ ZMod n)
    (hx : Function.Injective β) (hy : Function.Injective β.flip) :
    Function.Bijective β ∧ Function.Bijective β.flip := by
  have hX := card_addMonoidHom_zmod_le (n := n) (A := X)
  have hY := card_addMonoidHom_zmod_le (n := n) (A := Y)
  have hxy := (Nat.card_le_card_of_injective β hx).trans hY
  have hyx := (Nat.card_le_card_of_injective β.flip hy).trans hX
  exact ⟨hx.bijective_of_nat_card_le (hY.trans hyx), hy.bijective_of_nat_card_le (hX.trans hxy)⟩

namespace GroupDualityHypotheses

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
  {t : cohomology D 2 →+ ZMod n} (H : GroupDualityHypotheses n D t)

include H in
private theorem bijective_cohomologyMap_bidual [Finite D] (M : Rep.{u} (ULift.{u} ℤ) G)
    [Finite M] [IsDiscreteRep M] [IsDiscreteRep (dualRep D (dualRep D M))]
    (hM : ∀ m : M, n • m = 0) (r : ℕ) :
    Function.Bijective (cohomologyMap (toDualDual D M) r) := by
  let f := toDualDual D M
  have hf := bijective_toDualDual H.nonempty_addEquiv hM
  letI : Mono f := (Rep.mono_iff_injective f).2 hf.1
  letI : Epi f := (Rep.epi_iff_surjective f).2 hf.2
  letI : IsIso f := isIso_of_mono_of_epi f
  exact bijective_cohomologyMap_of_comp_eq_id f (asIso f).inv
    (asIso f).hom_inv_id (asIso f).inv_hom_id r

include H in
theorem bijective_one_both (M : Rep.{u} (ULift.{u} ℤ) G)
    [IsDiscreteRep M] [Finite M] (hM : ∀ m : M, n • m = 0) :
    Function.Bijective (dualityMap D (rfl : 1 + 1 = 2) t M) ∧
      Function.Bijective (dualityMap D (rfl : 1 + 1 = 2) t M).flip := by
  letI : Finite D := H.finite_D
  letI : Finite (dualRep D M) := finite_dualRep D M
  letI : IsDiscreteRep (dualRep D (dualRep D M)) := isDiscreteRep_dualRep D (dualRep D M)
  have hdual : ∀ x : dualRep D M, n • x = 0 := nsmul_dualRep_eq_zero H.nsmul_D
  letI : Finite (cohomology M 1) := H.finite_cohomology M hM 1 (Nat.le_succ 1)
  letI : Finite (cohomology (dualRep D M) 1) :=
    H.finite_cohomology (dualRep D M) hdual 1 (Nat.le_succ 1)
  refine bijective_pairing_of_injective_both _ (H.injective_one M hM) ?_
  intro y y' hy
  apply H.injective_one (dualRep D M) hdual
  ext z
  obtain ⟨x, rfl⟩ := (H.bijective_cohomologyMap_bidual M hM 1).2 z
  apply neg_injective
  rw [← dualityMap_one_transpose D M t, ← dualityMap_one_transpose D M t]
  exact DFunLike.congr_fun hy x

include H in
theorem bijective_two (M : Rep.{u} (ULift.{u} ℤ) G)
    [IsDiscreteRep M] [Finite M] (hM : ∀ m : M, n • m = 0) :
    Function.Bijective (dualityMap D (rfl : 2 + 0 = 2) t M) := by
  letI : Finite D := H.finite_D
  letI : Finite (dualRep D M) := finite_dualRep D M
  letI : IsDiscreteRep (dualRep D (dualRep D M)) := isDiscreteRep_dualRep D (dualRep D M)
  have hdual : ∀ x : dualRep D M, n • x = 0 := nsmul_dualRep_eq_zero H.nsmul_D
  letI : Finite (cohomology M 2) := H.finite_cohomology M hM 2 le_rfl
  letI : Finite (cohomology (dualRep D M) 0) :=
    H.finite_cohomology (dualRep D M) hdual 0 (Nat.zero_le 2)
  let β := dualityMap D (rfl : 2 + 0 = 2) t M
  let γ := (cohomologyMap (toDualDual D M) 2).hom.toAddMonoidHom
  have hflip : Function.Bijective β.flip :=
    bijective_of_bijective_comp (H.bijective_zero (dualRep D M) hdual) Function.bijective_id
      (γ := γ) (H.bijective_cohomologyMap_bidual M hM 2) (fun y x => dualityMap_two_transpose D M t x y)
  refine (bijective_pairing_of_injective_both β ?_ hflip.1).1
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hne
  obtain ⟨χ, hχ⟩ := zmod_exists_apply_ne_zero (nsmul_cohomology_eq_zero M hM 2) hne
  obtain ⟨y, hy⟩ := hflip.2 χ
  exact hχ ((DFunLike.congr_fun hy x).symm.trans (DFunLike.congr_fun hx y))

end GroupDualityHypotheses

end GroundTheory.ProfCoh
