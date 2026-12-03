import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CohomologyDualCoefficients
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CyclicAdditiveCharacterDual

/-! Dualizing against a cyclic module is exact on modules of the same
exponent. The finite bidual is identified by evaluation. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory

universe u

attribute [local instance 2000] Rep.hV2

section ULiftInt

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module (ULift.{u} ℤ) A]
  [Module (ULift.{u} ℤ) B]

variable (A B) in

def uliftIntLinearEquivAddHom : (A →ₗ[ULift.{u} ℤ] B) ≃+ (A →+ B) where
  toFun f := f.toAddMonoidHom
  invFun g :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun r a => by
        obtain ⟨k⟩ := r
        have h : (ULift.up k : ULift.{u} ℤ) = ((k : ℤ) : ULift.{u} ℤ) := by
          ext
          simp
        rw [RingHom.id_apply, h, Int.cast_smul_eq_zsmul (ULift.{u} ℤ) k a,
          Int.cast_smul_eq_zsmul (ULift.{u} ℤ) k (g a)]
        exact map_zsmul g k a }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem uliftIntLinearEquivAddHom_apply (f : A →ₗ[ULift.{u} ℤ] B) (a : A) :
    uliftIntLinearEquivAddHom A B f a = f a :=
  rfl

@[simp]
theorem uliftIntLinearEquivAddHom_symm_apply (g : A →+ B) (a : A) :
    (uliftIntLinearEquivAddHom A B).symm g a = g a :=
  rfl

end ULiftInt

variable {G : Type u} [Group G] {n : ℕ}

section Basic

variable {D M : Rep.{u} (ULift.{u} ℤ) G}

theorem nsmul_dualRep_eq_zero (hD : ∀ d : D, n • d = 0) (f : dualRep D M) : n • f = 0 := by
  let f' : M →ₗ[ULift.{u} ℤ] D := f
  change n • f' = 0
  refine LinearMap.ext fun m => ?_
  rw [LinearMap.smul_apply, hD, LinearMap.zero_apply]

theorem finite_of_nonempty_addEquiv [NeZero n] (hD : Nonempty (D ≃+ ZMod n)) : Finite D := by
  obtain ⟨e⟩ := hD
  exact Finite.of_equiv _ e.symm.toEquiv

theorem card_dualRep_le [NeZero n] (hD : Nonempty (D ≃+ ZMod n)) [Finite M] :
    Nat.card (dualRep D M) ≤ Nat.card M := by
  obtain ⟨e⟩ := hD
  let F : (M →ₗ[ULift.{u} ℤ] D) → (M →+ ZMod n) := fun f => e.toAddMonoidHom.comp f.toAddMonoidHom
  have hF : Function.Injective F := fun f f' h => LinearMap.ext fun m =>
    e.injective (DFunLike.congr_fun h m)
  exact (Nat.card_le_card_of_injective F hF).trans card_addMonoidHom_zmod_le

theorem exists_dualRep_apply_ne_zero [NeZero n] (hD : Nonempty (D ≃+ ZMod n))
    [Finite M] (hM : ∀ m : M, n • m = 0) {m : M} (hm : m ≠ 0) :
    ∃ f : M →ₗ[ULift.{u} ℤ] D, f m ≠ 0 := by
  obtain ⟨e⟩ := hD
  obtain ⟨χ, hχ⟩ := zmod_exists_apply_ne_zero hM hm
  refine ⟨(uliftIntLinearEquivAddHom M D).symm (e.symm.toAddMonoidHom.comp χ), fun h => hχ ?_⟩
  rw [uliftIntLinearEquivAddHom_symm_apply, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.map_eq_zero_iff] at h
  exact h

theorem bijective_toDualDual [NeZero n] (hD : Nonempty (D ≃+ ZMod n)) [Finite M]
    (hM : ∀ m : M, n • m = 0) : Function.Bijective (toDualDual D M).hom := by
  have : Finite D := finite_of_nonempty_addEquiv hD
  have : Finite (dualRep D M) := finite_dualRep D M
  have : Finite (dualRep D (dualRep D M)) := finite_dualRep D (dualRep D M)
  refine Function.Injective.bijective_of_nat_card_le ?_
    ((card_dualRep_le hD).trans (card_dualRep_le hD))
  rw [injective_iff_map_eq_zero]
  intro m hm
  by_contra hne
  obtain ⟨f, hf⟩ := exists_dualRep_apply_ne_zero hD hM hne
  exact hf (DFunLike.congr_fun hm f)

end Basic

@[simp]
theorem dualMap_zero {k : Type u} [CommRing k] (D : Rep.{u} k G) {A B : Rep.{u} k G} :
    dualMap D (0 : A ⟶ B) = 0 := by
  apply Rep.Hom.ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro a
  change f ((0 : A ⟶ B).hom a) = 0
  rw [Rep.zero_hom, Representation.IntertwiningMap.coe_zero, Pi.zero_apply, map_zero]

section Exact

attribute [local instance 3000] Submodule.Quotient.module

variable (D : Rep.{u} (ULift.{u} ℤ) G)

abbrev dualShortComplex (S : ShortComplex (Rep.{u} (ULift.{u} ℤ) G)) :
    ShortComplex (Rep.{u} (ULift.{u} ℤ) G) :=
  ShortComplex.mk (dualMap D S.g) (dualMap D S.f) (by
    rw [← dualMap_comp, S.zero, dualMap_zero])

variable {D}

theorem dualShortComplex_injective_f {S : ShortComplex (Rep.{u} (ULift.{u} ℤ) G)}
    (hS : S.ShortExact) : Function.Injective (dualShortComplex D S).f.hom := by
  have hg : Function.Surjective S.g.hom := (Rep.epi_iff_surjective _).1 hS.epi_g
  intro f₁ f₂ h
  refine LinearMap.ext fun c => ?_
  obtain ⟨b, rfl⟩ := hg c
  exact LinearMap.congr_fun h b

theorem dualShortComplex_exact {S : ShortComplex (Rep.{u} (ULift.{u} ℤ) G)}
    (hS : S.ShortExact) : (dualShortComplex D S).Exact := by
  have hg : Function.Surjective S.g.hom := (Rep.epi_iff_surjective _).1 hS.epi_g
  have hex : ∀ b : S.X₂, S.g.hom b = 0 → ∃ a : S.X₁, S.f.hom a = b := by
    have := (ShortComplex.exact_map_iff_of_faithful _
      (forget₂ (Rep.{u} (ULift.{u} ℤ) G) (ModuleCat.{u} (ULift.{u} ℤ)))).2 hS.exact
    exact (ShortComplex.moduleCat_exact_iff _).1 this
  rw [← ShortComplex.exact_map_iff_of_faithful _
    (forget₂ (Rep.{u} (ULift.{u} ℤ) G) (ModuleCat.{u} (ULift.{u} ℤ))),
    ShortComplex.moduleCat_exact_iff]
  intro φ₀ hφ₀
  let φ : S.X₂ →ₗ[ULift.{u} ℤ] D := φ₀
  have hφ : ∀ a : S.X₁, φ (S.f.hom a) = 0 := fun a => LinearMap.congr_fun hφ₀ a
  let g : S.X₂ →ₗ[ULift.{u} ℤ] S.X₃ := S.g.hom.toLinearMap
  have hker : LinearMap.ker g ≤ LinearMap.ker φ := by
    intro b hb
    obtain ⟨a, rfl⟩ := hex b hb
    exact hφ a
  let ψ : S.X₃ →ₗ[ULift.{u} ℤ] D :=
    ((LinearMap.ker g).liftQ φ hker).comp (g.quotKerEquivOfSurjective hg).symm.toLinearMap
  refine ⟨ψ, LinearMap.ext fun b => ?_⟩
  change ψ (g b) = φ b
  simp only [ψ, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]

theorem dualShortComplex_surjective_g [NeZero n] (hD : Nonempty (D ≃+ ZMod n))
    {S : ShortComplex (Rep.{u} (ULift.{u} ℤ) G)} (hS : S.ShortExact)
    (hn : ∀ x : S.X₂, n • x = 0) : Function.Surjective (dualShortComplex D S).g.hom := by
  obtain ⟨e⟩ := hD
  have hf : Function.Injective S.f.hom := (Rep.mono_iff_injective _).1 hS.mono_f
  intro ψ₀
  let ψ : S.X₁ →ₗ[ULift.{u} ℤ] D := ψ₀
  let h : S.X₁ →+ S.X₂ := S.f.hom.toLinearMap.toAddMonoidHom
  obtain ⟨Φ, hΦ⟩ := zmod_exists_comp_eq_of_ker_le hn h (e.toAddMonoidHom.comp ψ.toAddMonoidHom)
    (fun a ha => by
      rw [AddMonoidHom.mem_ker] at ha ⊢
      have : a = 0 := hf (by rw [map_zero]; exact ha)
      rw [this, map_zero])
  refine ⟨(uliftIntLinearEquivAddHom S.X₂ D).symm (e.symm.toAddMonoidHom.comp Φ),
    LinearMap.ext fun a => ?_⟩
  change e.symm (Φ (S.f.hom a)) = ψ a
  have := DFunLike.congr_fun hΦ a
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom] at this
  change e.symm (Φ (h a)) = ψ a
  rw [this, AddEquiv.symm_apply_apply]
  rfl

theorem dualShortComplex_shortExact [NeZero n] (hD : Nonempty (D ≃+ ZMod n))
    {S : ShortComplex (Rep.{u} (ULift.{u} ℤ) G)} (hS : S.ShortExact)
    (hn : ∀ x : S.X₂, n • x = 0) : (dualShortComplex D S).ShortExact where
  exact := dualShortComplex_exact hS
  mono_f := (Rep.mono_iff_injective _).2 (dualShortComplex_injective_f hS)
  epi_g := (Rep.epi_iff_surjective _).2 (dualShortComplex_surjective_g hD hS hn)

end Exact

end GroundTheory.ProfCoh
