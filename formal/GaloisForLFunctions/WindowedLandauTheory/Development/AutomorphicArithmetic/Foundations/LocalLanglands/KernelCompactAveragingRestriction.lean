import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.KernelCompactAveraging

/-! An intertwiner carries a translated compact average to the
average over the conjugated compact subgroup. A smaller subgroup
whose average vanishes then kills this image. -/

noncomputable section

namespace Representation

variable {G M V W : Type*} [Group G] [Group M] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : G →* M) (ρ : Representation ℂ G V) (ν : Representation ℂ f.ker W)
    (hρ : ∀ v : V, IsOpen {g : G | ρ g v = v})
    (hν : ∀ w : W, IsOpen {g : f.ker | ν g w = w}) (R : V →ₗ[ℂ] W)

theorem translatedCompactKernelAverage_map_eq_zero
    (hR : ∀ k : f.ker, ∀ v, R (ρ k.val v) = ν k (R v))
    (g : G) (L C : CompactOpenSubgroup f.ker)
    (hCL : C.val.toSubgroup ≤ (conjugateKernelCompactOpen f g L).val.toSubgroup)
    (v : V) (hv : compactFixedProjection ν hν C.val.toSubgroup C.2 (R (ρ g v)) = 0) :
    R (ρ g (compactFixedProjection
      (kernelRestrictionRepresentation f ρ) (smooth_kernelRestrictionRepresentation f ρ hρ)
      L.val.toSubgroup L.2 v)) = 0 := by
  let L' := conjugateKernelCompactOpen f g L
  let τ := kernelRestrictionRepresentation f ρ
  let hτ := smooth_kernelRestrictionRepresentation f ρ hρ
  have ht := compactFixedProjection_translateKernel f ρ hρ g L v
  have hmap : R (compactFixedProjection τ hτ L'.val.toSubgroup L'.2 (ρ g v)) =
      compactFixedProjection ν hν L'.val.toSubgroup L'.2 (R (ρ g v)) :=
    compactFixedProjection_transport τ ν hτ hν L'.val.toSubgroup L'.val.toSubgroup L'.2 L'.2
      (MonoidHom.id _) (fun k => ⟨k, rfl⟩) R (fun k w => hR k.val w) (ρ g v)
  calc
    _ = compactFixedProjection ν hν L'.val.toSubgroup L'.2 (R (ρ g v)) :=
      (congrArg R ht).trans hmap
    _ = compactFixedProjection ν hν L'.val.toSubgroup L'.2
        (compactFixedProjection ν hν C.val.toSubgroup C.2 (R (ρ g v))) :=
      (compactFixedProjection_larger_apply ν hν C.val.toSubgroup L'.val.toSubgroup
        C.2 L'.2 hCL (R (ρ g v))).symm
    _ = 0 := (congrArg (compactFixedProjection ν hν L'.val.toSubgroup L'.2) hv).trans (map_zero _)

end Representation

#print axioms Representation.translatedCompactKernelAverage_map_eq_zero
