import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCochainElements
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-! The first differential on locally constant cochains is the usual inhomogeneous coboundary. -/

namespace GroundTheory.ProfCoh

open CategoryTheory groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep k G) [IsDiscreteRep A]

theorem cochainOf_d₁₂ (b : (cochainsComplex A).X 1) (s : Fin 2 → G) :
    cochainOf A ((cochainsComplex A).d 1 2 b) s =
      A.ρ (s 0) (cochainOf A b (fun _ => s 1)) -
        cochainOf A b (fun _ => s 0 * s 1) + cochainOf A b (fun _ => s 0) := by
  let z := cochainOf A b
  let p := piFinTwoEquiv (fun _ : Fin 2 => G)
  have h := congrArg (fun f => f.hom z (p s)) (comp_d₁₂_eq A)
  change A.ρ (s 0) (z (fun _ => s 1)) - z (fun _ => s 0 * s 1) + z (fun _ => s 0) =
    ((inhomogeneousCochains A).d 1 2).hom z (p.symm (p s)) at h
  rw [Equiv.symm_apply_apply] at h
  rw [cochainOf_d]
  simpa only [inhomogeneousCochains.d_def, CochainComplex.of.d, Nat.reduceAdd, ↓reduceDIte,
    eqToHom_refl, Category.comp_id] using h.symm

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.cochainOf_d₁₂
