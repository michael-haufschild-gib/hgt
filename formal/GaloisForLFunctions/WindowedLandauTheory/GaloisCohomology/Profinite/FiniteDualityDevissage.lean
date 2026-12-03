import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CoinducedCyclicCupDuality
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteCoinducedDevissage

/-! Dévissage of cohomological duality from cyclic coefficients and degree-three vanishing. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory MonoidalCategory Limits

universe u

attribute [local instance 2000] Rep.hV2

section Helpers

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem cohomologyMap_zero_invariant {A B : Rep.{u} k G}
    [IsDiscreteRep A] [IsDiscreteRep B] (f : A ⟶ B) (v : A.ρ.invariants) :
    (cohomologyMap f 0).hom ((H0Iso A).inv.hom v) =
      (H0Iso B).inv.hom (((Rep.invariantsFunctor k G).map f).hom v) := by
  obtain ⟨x, hx, hxc⟩ := exists_cocycle_H0Iso_inv A v
  obtain ⟨y, hy, hyc⟩ := exists_cocycle_H0Iso_inv B (((Rep.invariantsFunctor k G).map f).hom v)
  rw [← hx, ← hy, cohomologyMap_cohomologyπ]
  congr 1
  apply cocycles_ext
  rw [cochainOf_cocycleι_cyclesMap, hxc, hyc]
  rfl

private theorem injective_cohomologyMap_zero {A B : Rep.{u} k G} [IsDiscreteRep A]
    [IsDiscreteRep B] (f : A ⟶ B) (hf : Function.Injective f.hom) :
    Function.Injective (cohomologyMap f 0).hom := by
  intro x y h
  obtain ⟨a, rfl⟩ := (H0Iso A).symm.toLinearEquiv.surjective x
  obtain ⟨b, rfl⟩ := (H0Iso A).symm.toLinearEquiv.surjective y
  change (cohomologyMap f 0).hom ((H0Iso A).inv.hom a) =
    (cohomologyMap f 0).hom ((H0Iso A).inv.hom b) at h
  rw [cohomologyMap_zero_invariant, cohomologyMap_zero_invariant] at h
  have e := (H0Iso B).symm.toLinearEquiv.injective h
  have hab : a = b := Subtype.ext (hf (congrArg Subtype.val e))
  rw [hab]

private theorem isDiscreteRep_of_surjective {A B : Rep.{u} k G} [IsDiscreteRep A]
    (f : A ⟶ B) (hf : Function.Surjective f.hom) : IsDiscreteRep B := by
  refine ⟨fun b => ?_⟩
  obtain ⟨a, rfl⟩ := hf b
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  refine Filter.mem_of_superset ((isOpen_stabilizer A a).mem_nhds (one_mem _)) fun g hg => ?_
  change A.ρ g a = a at hg
  change B.ρ g (f.hom a) = f.hom a
  rw [← Rep.hom_comm_apply, hg]

end Helpers

section Core

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]

structure GroupDualityHypotheses (n : ℕ) (D : Rep.{u} (ULift.{u} ℤ) Γ) [IsDiscreteRep D]
    (t : cohomology D 2 →+ ZMod n) : Prop where
  nonempty_addEquiv : Nonempty (D ≃+ ZMod n)
  finite_cohomology : ∀ (M : Rep.{u} (ULift.{u} ℤ) Γ) [IsDiscreteRep M] [Finite M],
    (∀ m : M, n • m = 0) → ∀ i, i ≤ 2 → Finite (cohomology M i)
  subsingleton_three : ∀ (M : Rep.{u} (ULift.{u} ℤ) Γ) [IsDiscreteRep M] [Finite M],
    (∀ m : M, n • m = 0) → Subsingleton (cohomology M 3)
  bijective_cores : ∀ W : OpenSubgroup Γ,
    Function.Bijective (t.comp (cohomologyCores W D 2).hom.toAddMonoidHom)
  injective_cyclic_one : ∀ W : OpenSubgroup Γ,
    Function.Injective (fun x => (t.comp (cohomologyCores W D 2).hom.toAddMonoidHom).comp
      (bilinAddHom (cupPairing (zmodMulPairing n (Rep.res (W : Subgroup Γ).subtype D)
        (nsmul_eq_zero_of_nonempty_addEquiv nonempty_addEquiv)) (rfl : 1 + 1 = 2)) x))

namespace GroupDualityHypotheses

variable {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) Γ} [IsDiscreteRep D]
  {t : cohomology D 2 →+ ZMod n} (H : GroupDualityHypotheses n D t)

include H in
theorem finite_D : Finite D :=
  finite_of_nonempty_addEquiv H.nonempty_addEquiv

omit [NeZero n] in
include H in
theorem nsmul_D (d : D) : n • d = 0 :=
  nsmul_eq_zero_of_nonempty_addEquiv H.nonempty_addEquiv d

include H in
/-- Finite sums of coinduced cyclic modules provide an embedding with the required pairings. -/
theorem exists_devissage (M : Rep.{u} (ULift.{u} ℤ) Γ) [IsDiscreteRep M] [Finite M]
    (hM : ∀ m : M, n • m = 0) :
    ∃ (I Q : Rep.{u} (ULift.{u} ℤ) Γ) (_ : IsDiscreteRep I) (_ : IsDiscreteRep Q) (_ : Finite I)
      (_ : Finite Q) (i : M ⟶ I) (p : I ⟶ Q) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧ (∀ x : I, n • x = 0) ∧ (∀ x : Q, n • x = 0) ∧
      Function.Bijective (dualityMap D (rfl : 0 + 2 = 2) t I) ∧
      Function.Injective (dualityMap D (rfl : 1 + 1 = 2) t I) := by
  obtain ⟨W, J, _, i, hi⟩ := exists_injective_biproduct_coind (n := n) M hM
  let X := fun _ : J => Rep.coind (W : Subgroup Γ).subtype (zmodRep.{u} (W : Subgroup Γ) n)
  have hzero : Function.Bijective (dualityMap D (rfl : 0 + 2 = 2) t (⨁ X)) := by
    apply bijective_dualityMap_biproduct
    intro j
    obtain ⟨α, γ, hcup⟩ := dualityMap_coind_coordinates D H.nonempty_addEquiv t W (rfl : 0 + 2 = 2)
    exact bijective_of_bijective_comp
      (bijective_zmodMulPairing_zero (Rep.res (W : Subgroup Γ).subtype D) H.nsmul_D _
        (H.bijective_cores W) rfl) α.bijective (γ := γ.toAddMonoidHom) γ.bijective hcup
  have hone : Function.Injective (dualityMap D (rfl : 1 + 1 = 2) t (⨁ X)) := by
    apply injective_dualityMap_biproduct
    intro j
    obtain ⟨α, γ, hcup⟩ := dualityMap_coind_coordinates D H.nonempty_addEquiv t W (rfl : 1 + 1 = 2)
    intro x x' h
    apply α.injective
    apply H.injective_cyclic_one W
    ext v
    obtain ⟨y, rfl⟩ := γ.surjective v
    exact (hcup x y).symm.trans ((DFunLike.congr_fun h y).trans (hcup x' y))
  have hnI : ∀ x : ((⨁ fun _ : J => Rep.coind (W : Subgroup Γ).subtype
      (zmodRep.{u} (W : Subgroup Γ) n) : Rep.{u} (ULift.{u} ℤ) Γ) : Type u), n • x = 0 := by
    intro x
    rw [biproduct_eq_sum _ x, Finset.smul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← map_nsmul, nsmul_coind_zmodRep_eq_zero W, map_zero]
  have hmono : Mono i := (Rep.mono_iff_injective i).2 hi
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' (S.exact_of_g_is_cokernel (cokernelIsCokernel i)) hmono
      (inferInstance : Epi (cokernel.π i))
  have hsurj : Function.Surjective (cokernel.π i).hom :=
    (Rep.epi_iff_surjective _).1 inferInstance
  have hQd : IsDiscreteRep (cokernel i) := isDiscreteRep_of_surjective (cokernel.π i) hsurj
  have hQf : Finite ((cokernel i : Rep.{u} (ULift.{u} ℤ) Γ) : Type u) :=
    Finite.of_surjective _ hsurj
  refine ⟨_, cokernel i, inferInstance, hQd, inferInstance, hQf, i, cokernel.π i,
    cokernel.condition i, hS, hnI, fun x => ?_, hzero, hone⟩
  obtain ⟨y, rfl⟩ := hsurj x
  rw [← map_nsmul, hnI, map_zero]

end GroupDualityHypotheses

end Core

section Steps

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) Γ} [IsDiscreteRep D]
  {t : cohomology D 2 →+ ZMod n}

namespace GroupDualityHypotheses

variable (H : GroupDualityHypotheses n D t)

include H in

theorem injective_zero (M : Rep.{u} (ULift.{u} ℤ) Γ) [IsDiscreteRep M] [Finite M]
    (hM : ∀ m : M, n • m = 0) : Function.Injective (dualityMap D (rfl : 0 + 2 = 2) t M) := by
  letI : Finite D := H.finite_D
  obtain ⟨I, Q, _, _, _, _, i, p, w, hS, hnI, hnQ, hI0, hI1⟩ := H.exists_devissage M hM
  have hi : Function.Injective i.hom := (Rep.mono_iff_injective i).1 hS.mono_f
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h1 : dualityMap D (rfl : 0 + 2 = 2) t I ((cohomologyMap i 0).hom x) = 0 := by
    ext y
    rw [dualityMap_cohomologyMap D (rfl : 0 + 2 = 2) t i x y, hx]
    rfl
  have h2 : (cohomologyMap i 0).hom x = 0 := (injective_iff_map_eq_zero _).1 hI0.1 _ h1
  exact (injective_iff_map_eq_zero _).1 (injective_cohomologyMap_zero i hi) x h2

include H in

theorem surjective_zero (M : Rep.{u} (ULift.{u} ℤ) Γ) [IsDiscreteRep M] [Finite M]
    (hM : ∀ m : M, n • m = 0) : Function.Surjective (dualityMap D (rfl : 0 + 2 = 2) t M) := by
  letI : Finite D := H.finite_D
  obtain ⟨I, Q, _, _, _, _, i, p, w, hS, hnI, hnQ, hI0, hI1⟩ := H.exists_devissage M hM
  let S := ShortComplex.mk i p w
  have hT : (dualShortComplex D S).ShortExact :=
    dualShortComplex_shortExact H.nonempty_addEquiv hS hnI
  have hsurj : Function.Surjective (cohomologyMap (dualMap D i) 2).hom := by
    intro y
    have : Subsingleton (cohomology (dualRep D Q) 3) :=
      H.subsingleton_three (dualRep D Q) (nsmul_dualRep_eq_zero H.nsmul_D)
    exact (ShortComplex.moduleCat_exact_iff _).1 (cohomology_exact₃ hT 2 3 rfl) y
      (Subsingleton.elim _ _)
  intro l
  obtain ⟨v, hv⟩ := hI0.2 (l.comp (cohomologyMap (dualMap D i) 2).hom.toAddMonoidHom)
  have hpv : (cohomologyMap p 0).hom v = 0 := by
    apply (injective_iff_map_eq_zero _).1 (H.injective_zero Q hnQ)
    ext y
    rw [dualityMap_cohomologyMap D (rfl : 0 + 2 = 2) t p v y, hv]
    change l ((cohomologyMap (dualMap D p) 2 ≫ cohomologyMap (dualMap D i) 2).hom y) = 0
    rw [← cohomologyMap_comp, ← dualMap_comp, w, dualMap_zero, cohomologyMap_zero]
    exact map_zero l
  obtain ⟨m, hm⟩ := (ShortComplex.moduleCat_exact_iff _).1 (cohomology_exact₂ hS 0) v hpv
  refine ⟨m, ?_⟩
  ext y
  obtain ⟨z, rfl⟩ := hsurj y
  rw [← dualityMap_cohomologyMap D (rfl : 0 + 2 = 2) t i m z]
  change dualityMap D (rfl : 0 + 2 = 2) t I ((cohomologyMap S.f 0).hom m) z = _
  rw [hm, hv]
  rfl

include H in
theorem bijective_zero (M : Rep.{u} (ULift.{u} ℤ) Γ) [IsDiscreteRep M] [Finite M]
    (hM : ∀ m : M, n • m = 0) : Function.Bijective (dualityMap D (rfl : 0 + 2 = 2) t M) :=
  ⟨H.injective_zero M hM, H.surjective_zero M hM⟩

include H in

theorem injective_one (M : Rep.{u} (ULift.{u} ℤ) Γ) [IsDiscreteRep M] [Finite M]
    (hM : ∀ m : M, n • m = 0) : Function.Injective (dualityMap D (rfl : 1 + 1 = 2) t M) := by
  letI : Finite D := H.finite_D
  obtain ⟨I, Q, _, _, _, _, i, p, w, hS, hnI, hnQ, hI0, hI1⟩ := H.exists_devissage M hM
  let S := ShortComplex.mk i p w
  have hT : (dualShortComplex D S).ShortExact :=
    dualShortComplex_shortExact H.nonempty_addEquiv hS hnI
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h1 : dualityMap D (rfl : 1 + 1 = 2) t I ((cohomologyMap i 1).hom x) = 0 := by
    ext y
    rw [dualityMap_cohomologyMap D (rfl : 1 + 1 = 2) t i x y, hx]
    rfl
  have hix : (cohomologyMap i 1).hom x = 0 := (injective_iff_map_eq_zero _).1 hI1 _ h1
  obtain ⟨q, hq⟩ := (ShortComplex.moduleCat_exact_iff _).1 (cohomology_exact₁ hS 0 1 rfl) x hix
  have hker : ((cohomologyMap (dualMap D p) 2).hom.toAddMonoidHom).ker ≤
      (dualityMap D (rfl : 0 + 2 = 2) t Q q).ker := by
    intro z hz
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 (cohomology_exact₁ hT 1 2 rfl) z hz
    rw [AddMonoidHom.mem_ker]
    rw [← hy]
    have e := dualityMap_δ (t := t) hS hT q y
    change dualityMap D (rfl : 1 + 1 = 2) t M ((δ hS 0 1 rfl).hom q) y = _ at e
    rw [hq, hx] at e
    exact neg_eq_zero.1 e.symm
  obtain ⟨ψ, hψ⟩ := zmod_exists_comp_eq_of_ker_le
    (nsmul_cohomology_eq_zero _ (nsmul_dualRep_eq_zero H.nsmul_D) 2) _ _ hker
  obtain ⟨v, hv⟩ := hI0.2 ψ
  have hpv : (cohomologyMap p 0).hom v = q := by
    apply H.injective_zero Q hnQ
    ext z
    rw [dualityMap_cohomologyMap D (rfl : 0 + 2 = 2) t p v z, hv, ← hψ]
    rfl
  rw [← hq, ← hpv]
  exact congrArg (fun φ => φ.hom v) (comp_δ hS 0 1 rfl)


end GroupDualityHypotheses

end Steps

end GroundTheory.ProfCoh
