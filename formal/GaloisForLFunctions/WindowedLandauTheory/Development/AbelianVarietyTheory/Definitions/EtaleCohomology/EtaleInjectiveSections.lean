import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleSimplicialCohomology
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-! The sections of an injective étale module sheaf are injective modules.
Sheafification is left exact, and the left adjoint of evaluation is a coproduct. -/

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace GlobalTheory.EtC

private instance evalLeft_preservesMono (S : Type 1) [Ring S] (c : Scheme.{0}ᵒᵖ) :
    (evaluationLeftAdjoint (ModuleCat.{1} S) c).PreservesMonomorphisms where
  preserves {a b} f _ := by
    have : AB4OfSize.{0} (ModuleCat.{1} S) := AB4OfSize_shrink.{0, 1} _
    rw [NatTrans.mono_iff_mono_app']
    intro t
    have h : ((evaluationLeftAdjoint (ModuleCat.{1} S) c).map f).app t =
        colim.map (Discrete.natTrans (fun _ => f) :
          Discrete.functor (fun _ : c ⟶ t => a) ⟶ Discrete.functor (fun _ : c ⟶ t => b)) := by
      apply Sigma.hom_ext
      intro g
      simp only [evaluationLeftAdjoint_map_app]
      erw [colimit.ι_desc]
      try rfl
    rw [h]
    have : HasExactColimitsOfShape (Discrete (c ⟶ t)) (ModuleCat.{1} S) := inferInstance
    have : PreservesFiniteLimits (colim : (Discrete (c ⟶ t) ⥤ ModuleCat.{1} S) ⥤ _) := inferInstance
    have hm : Mono (Discrete.natTrans (fun _ => f) :
        Discrete.functor (fun _ : c ⟶ t => a) ⟶ Discrete.functor (fun _ : c ⟶ t => b)) :=
      have : ∀ X, Mono ((Discrete.natTrans (fun _ => f) :
          Discrete.functor (fun _ : c ⟶ t => a) ⟶ Discrete.functor (fun _ : c ⟶ t => b)).app X) :=
        fun _ => inferInstanceAs (Mono f)
      NatTrans.mono_of_mono_app _
    exact Functor.map_mono colim _

theorem sec_injective (S : Type) [CommRing S] (M : Shv S) [Injective M] (U : Scheme.{0}) :
    Injective (M.obj.obj (op U)) := by
  have h1 : Injective M.obj :=
    (sheafificationAdjunction Scheme.etaleTopology (ModuleCat.{1} (ULift.{1} S))).map_injective M inferInstance
  exact (evaluationAdjunctionRight (ModuleCat.{1} (ULift.{1} S)) (op U)).map_injective M.obj h1

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.sec_injective
