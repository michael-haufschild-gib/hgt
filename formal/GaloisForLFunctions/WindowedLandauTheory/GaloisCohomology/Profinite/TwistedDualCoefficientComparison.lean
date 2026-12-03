import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CohomologyDualExactness
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.Hypotheses.GalCohDefs
import Mathlib.Algebra.Module.ZMod

/-! Equivariant additive coordinates transport twisted ZMod duals to
evaluation duals with roots-of-unity coefficients. -/

namespace GroundTheory.ProfCoh

open CategoryTheory ReciprocityTheory.Gal MonoidalCategory TensorProduct

attribute [local instance 2000] Rep.hV2

variable {n : ℕ} {G M : Type} [Group G] [AddCommGroup M] [Module (ZMod n) M]
  {A D : Rep.{0} (ULift.{0} ℤ) G} (e : M ≃+ A) (d : ZMod n ≃+ D)

def twistedDualCoefficientEquiv : TDual (ZMod n) M ≃+ dualRep D A where
  toFun f := (uliftIntLinearEquivAddHom A D).symm
    (d.toAddMonoidHom.comp ((f : M →ₗ[ZMod n] ZMod n).toAddMonoidHom.comp e.symm.toAddMonoidHom))
  invFun f :=
    (d.symm.toAddMonoidHom.comp (f.toAddMonoidHom.comp e.toAddMonoidHom)).toZModLinearMap n
  left_inv f := LinearMap.ext fun m => by
    change d.symm (d (f (e.symm (e m)))) = f m
    rw [d.symm_apply_apply, e.symm_apply_apply]
  right_inv f := LinearMap.ext fun m => by
    change d (d.symm (f (e (e.symm m)))) = f m
    rw [d.apply_symm_apply, e.apply_symm_apply]
  map_add' f f' := LinearMap.ext fun a => by
    change d (f (e.symm a) + f' (e.symm a)) = d (f (e.symm a)) + d (f' (e.symm a))
    exact map_add d _ _

theorem twistedDualCoefficientEquiv_apply (f : TDual (ZMod n) M) (m : M) :
    (twistedDualCoefficientEquiv e d f : A →ₗ[ULift.{0} ℤ] D) (e m) = d (f m) := by
  change d (f (e.symm (e m))) = d (f m)
  rw [e.symm_apply_apply]

theorem twistedDualCoefficientEquiv_equivariant (χ : G →* (ZMod n)ˣ)
    (ρ : Representation (ZMod n) G M)
    (he : ∀ g m, e (ρ g m) = A.ρ g (e m))
    (hd : ∀ g x, d (charRep χ g x) = D.ρ g (d x))
    (g : G) (f : TDual (ZMod n) M) :
    twistedDualCoefficientEquiv e d (twDual χ ρ g f) =
      (dualRep D A).ρ g (twistedDualCoefficientEquiv e d f) := by
  apply LinearMap.ext
  intro a
  obtain ⟨m, rfl⟩ := e.surjective a
  rw [twistedDualCoefficientEquiv_apply, dualRep_ρ_apply, ← he,
    twistedDualCoefficientEquiv_apply, ← hd, twDual_apply, charRep_apply]

end GroundTheory.ProfCoh
