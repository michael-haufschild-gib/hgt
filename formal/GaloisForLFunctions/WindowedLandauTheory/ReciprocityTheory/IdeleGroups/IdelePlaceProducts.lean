import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.CompactFiniteIdeleUnits
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IdelesFromLocalUnits
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! An idele is the convergent product of its individual place coordinates.
A continuous map to a discrete group sends this to a finite product. -/

noncomputable section

open NumberField IsDedekindDomain Filter Function
open scoped Topology

namespace GlobalTheory.Reciprocity.IdeleGroup

variable {K : Type*} [Field K] [NumberField K]

/-- The idele consisting of the selected coordinate of an idele and identity elsewhere. -/
def placeCoordinate (x : IdeleGroup K) :
    InfinitePlace K ⊕ HeightOneSpectrum (𝓞 K) → IdeleGroup K
  | .inl w => infiniteEmbedding w (infiniteProj w x)
  | .inr v => finiteEmbedding v (finiteProj v x)

private def integralIdeleHom : FiniteIntegralUnits K →* IdeleGroup K where
  toFun := finiteIntegralIdele
  map_one' := ext_of_localUnits (fun _ => by simp) (fun _ => by simp)
  map_mul' _ _ := ext_of_localUnits (fun _ => by simp) (fun _ => by simp)

private theorem integralIdeleHom_mulSingle [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (v : HeightOneSpectrum (𝓞 K)) (a : (FiniteIntegralUnits K)) :
    integralIdeleHom (Pi.mulSingle v (a v)) = finiteEmbedding v (a v).val := by
  apply ext_of_localUnits
  · intro w
    by_cases hw : w = v
    · subst w
      simp [integralIdeleHom, finiteProj_finiteEmbedding]
    · simp [integralIdeleHom, Pi.mulSingle_eq_of_ne hw, finiteProj_finiteEmbedding_of_ne hw]
  · intro w
    simp [integralIdeleHom, infiniteProj_finiteEmbedding]

theorem hasProd_placeCoordinate (x : IdeleGroup K) : HasProd (placeCoordinate x) x := by
  classical
  have hS : {v : HeightOneSpectrum (𝓞 K) |
      finiteProj v x ∉ (Submonoid.ofClass (v.adicCompletionIntegers K)).units}.Finite :=
    eventually_cofinite.mp (eventually_finiteProj_integralUnits x)
  let S := hS.toFinset
  let a : FiniteIntegralUnits K := fun v => if hv : v ∈ S then 1 else
    ⟨finiteProj v x, by
      by_contra hm
      exact hv (hS.mem_toFinset.mpr hm)⟩
  let f (v : HeightOneSpectrum (𝓞 K)) :=
    if v ∈ S then finiteEmbedding v (finiteProj v x) else 1
  have hpS : HasProd f (∏ v ∈ S, f v) :=
    hasProd_prod_of_ne_finset_one fun v hv => by simp [f, hv]
  have hpUnits : HasProd (fun v => Pi.mulSingle v (a v)) a := Pi.hasProd.mpr fun v => by
    have h := hasProd_single (f := fun w => Pi.mulSingle w (a w) v) v
      (fun w hw => Pi.mulSingle_eq_of_ne hw.symm _)
    simpa only [Pi.mulSingle_eq_same] using h
  have hpInt := hpUnits.map integralIdeleHom continuous_finiteIntegralIdele
  have hmul : (fun v => f v * integralIdeleHom (Pi.mulSingle v (a v))) =
      (placeCoordinate x ∘ Sum.inr) := by
    funext v
    rw [integralIdeleHom_mulSingle]
    by_cases hv : v ∈ S <;> simp [f, a, hv, Function.comp_apply, placeCoordinate]
  have hpFin : HasProd (placeCoordinate x ∘ Sum.inr) ((∏ v ∈ S, f v) * integralIdeleHom a) := by
    rw [← hmul]
    exact hpS.mul hpInt
  have hpInf : HasProd (placeCoordinate x ∘ Sum.inl)
      (∏ w : InfinitePlace K, infiniteEmbedding w (infiniteProj w x)) :=
    hasProd_fintype _
  let y := (∏ w : InfinitePlace K, infiniteEmbedding w (infiniteProj w x)) *
    ((∏ v ∈ S, f v) * integralIdeleHom a)
  have hp : HasProd (placeCoordinate x) y := hpInf.sum hpFin
  have hy : y = x := by
    apply ext_of_localUnits
    · intro v
      apply (hp.map (finiteProj v) (continuous_finiteProj v)).unique
      have hs := hasProd_single (f := finiteProj v ∘ placeCoordinate x) (Sum.inr v) (by
        intro j hj
        rcases j with w | w
        · exact finiteProj_infiniteEmbedding K v w (infiniteProj w x)
        · apply finiteProj_finiteEmbedding_of_ne
          exact fun hvw => hj (congrArg Sum.inr hvw.symm))
      simpa only [Function.comp_apply, placeCoordinate, finiteProj_finiteEmbedding] using hs
    · intro w
      apply (hp.map (infiniteProj w) (continuous_infiniteProj w)).unique
      have hs := hasProd_single (f := infiniteProj w ∘ placeCoordinate x) (Sum.inl w) (by
        intro j hj
        rcases j with v | v
        · apply infiniteProj_infiniteEmbedding_of_ne
          exact fun hwv => hj (congrArg Sum.inl hwv.symm)
        · exact infiniteProj_finiteEmbedding K w v (finiteProj v x))
      simpa only [Function.comp_apply, placeCoordinate, infiniteProj_infiniteEmbedding] using hs
  simpa only [hy] using hp

theorem discreteHom_placeCoordinate
    {G : Type*} [CommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    (φ : IdeleGroup K →* G) (hφ : Continuous φ) (x : IdeleGroup K) :
    (mulSupport (φ ∘ placeCoordinate x)).Finite ∧
      (∏ᶠ v, φ (placeCoordinate x v)) = φ x := by
  classical
  have hp := (hasProd_placeCoordinate x).map φ hφ
  have he : ∀ᶠ S : Finset (InfinitePlace K ⊕ HeightOneSpectrum (𝓞 K)) in atTop,
      (∏ v ∈ S, φ (placeCoordinate x v)) = φ x :=
    hp ((isOpen_discrete _).mem_nhds (Set.mem_singleton _))
  obtain ⟨S, hS⟩ := eventually_atTop.mp he
  have hprod := hS S le_rfl
  have hsupp : mulSupport (φ ∘ placeCoordinate x) ⊆ (S : Set _) := by
    intro v hv
    by_contra hnv
    have hi := hS (insert v S) (Finset.subset_insert v S)
    rw [Finset.prod_insert hnv, hprod] at hi
    exact hv (mul_right_cancel (hi.trans (one_mul _).symm))
  refine ⟨S.finite_toSet.subset hsupp, ?_⟩
  change (∏ᶠ v, (φ ∘ placeCoordinate x) v) = φ x
  exact (finprod_eq_prod_of_mulSupport_subset _ hsupp).trans hprod

end GlobalTheory.Reciprocity.IdeleGroup

#print axioms GlobalTheory.Reciprocity.IdeleGroup.hasProd_placeCoordinate
#print axioms GlobalTheory.Reciprocity.IdeleGroup.discreteHom_placeCoordinate
