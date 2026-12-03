import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CohomologyDualExactness
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CyclicCoefficientPairing

/-! Evaluation at one identifies the dual of the cyclic trivial
representation with the coefficient module. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory MonoidalCategory TensorProduct

universe u

attribute [local instance 2000] Rep.hV2

variable {G : Type u} [Group G] {n : ℕ}

section Evaluation

variable {k : Type u} [CommRing k]

def dualEvalAt (D X : Rep.{u} k G) (x : X) (hx : ∀ g : G, X.ρ g x = x) : dualRep D X ⟶ D :=
  Rep.ofHom ⟨{ toFun := fun ν => (ν : X →ₗ[k] D) x
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl }, fun σ => LinearMap.ext fun ν => by
    change D.ρ σ ((ν : X →ₗ[k] D) (X.ρ σ⁻¹ x)) = D.ρ σ ((ν : X →ₗ[k] D) x)
    rw [hx]⟩

theorem tensorHom_dualEvalAt (D X : Rep.{u} k G) (x : X) (hx : ∀ g : G, X.ρ g x = x)
    (μ : X ⊗ D ⟶ D) (h : ∀ (a : X) (ν : X →ₗ[k] D), μ.hom (a ⊗ₜ[k] ν x : (X ⊗ D : Rep k G)) = ν a) :
    (𝟙 X ⊗ₘ dualEvalAt D X x hx) ≫ μ = evalPairing D X := by
  ext y
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a ν =>
    change μ.hom (a ⊗ₜ[k] (ν : X →ₗ[k] D) x : (X ⊗ D : Rep k G)) = (ν : X →ₗ[k] D) a
    exact h a ν
  | add y z hy hz => simp only [map_add, hy, hz]

end Evaluation

theorem zmodRep_eq_zsmul (G : Type*) [Group G] (n : ℕ) (k : ℤ) :
    (ULift.up (k : ZMod n) : zmodRep.{u} G n) = k • (ULift.up 1 : zmodRep.{u} G n) := by
  apply ULift.ext
  change (k : ZMod n) = k • (1 : ZMod n)
  rw [zsmul_one]

section ZModDual

private abbrev zmodULiftModule (n : ℕ) : Module (ULift.{u} ℤ) (ULift.{u} (ZMod n)) :=
  (zmodRep.{u} PUnit.{u + 1} n).hV2

attribute [local instance 3000] zmodULiftModule

variable (n) (D : Rep.{u} (ULift.{u} ℤ) G) (hD : ∀ d : D, n • d = 0)

def zmodDualHom : dualRep D (zmodRep.{u} G n) ⟶ D :=
  dualEvalAt D (zmodRep.{u} G n) (ULift.up 1) fun _ => rfl

theorem zmodDualHom_hom_apply (ν : dualRep D (zmodRep.{u} G n)) :
    (zmodDualHom n D).hom ν = ν (ULift.up 1 : zmodRep.{u} G n) :=
  rfl

theorem dualRep_zmodRep_apply (ν : dualRep D (zmodRep.{u} G n)) (a : ZMod n) :
    ν (ULift.up a : zmodRep.{u} G n) = (ZMod.cast a : ℤ) • ν (ULift.up 1 : zmodRep.{u} G n) := by
  conv_lhs => rw [← ZMod.intCast_zmod_cast a]
  rw [zmodRep_eq_zsmul G n, map_zsmul]

include hD in
theorem bijective_zmodDualHom : Function.Bijective (zmodDualHom n D).hom := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro ν hν
    rw [zmodDualHom_hom_apply] at hν
    refine DFunLike.ext _ _ fun a => ?_
    obtain ⟨a⟩ := a
    rw [dualRep_zmodRep_apply, hν, zsmul_zero]
    rfl
  · intro d
    refine ⟨(uliftIntLinearEquivAddHom (zmodRep.{u} G n) D).symm
      ((zmodMulAddHom n hD).flip d |>.comp
        ((AddEquiv.ulift : ULift.{u} (ZMod n) ≃+ ZMod n).toAddMonoidHom.comp
          (AddMonoidHom.id (zmodRep.{u} G n)))), ?_⟩
    change (zmodMulAddHom n hD) 1 d = d
    rw [zmodMulAddHom_apply]
    rw [zsmul_eq_zsmul_of_intCast_eq hD (b := 1) (by simp) d, one_zsmul]

def zmodDualIso : dualRep D (zmodRep.{u} G n) ≅ D := by
  let f := zmodDualHom n D
  have hf := bijective_zmodDualHom n D hD
  letI : Mono f := (Rep.mono_iff_injective f).2 hf.1
  letI : Epi f := (Rep.epi_iff_surjective f).2 hf.2
  letI : IsIso f := isIso_of_mono_of_epi f
  exact asIso f

theorem tensorHom_zmodDualIso_zmodMulPairing :
    (𝟙 (zmodRep.{u} G n) ⊗ₘ (zmodDualIso n D hD).hom) ≫ zmodMulPairing n D hD =
      evalPairing D (zmodRep.{u} G n) :=
  tensorHom_dualEvalAt D (zmodRep.{u} G n) (ULift.up 1) (fun _ => rfl) _ fun a ν => by
    obtain ⟨a⟩ := a
    change zmodMulAddHom n hD a (ν (ULift.up 1)) = ν (ULift.up a)
    rw [zmodMulAddHom_apply]
    exact (dualRep_zmodRep_apply n D ν a).symm

end ZModDual

end GroundTheory.ProfCoh
