import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.IdelicProductNorm

/-! The norm equations over individual places glue when the chosen
finite preimages are integral units. -/

noncomputable section

open NumberField IsDedekindDomain Filter
open scoped GlobalTheory.Reciprocity.AdicLiesOver NumberField.LiesOver

namespace GlobalTheory.Reciprocity

open IdeleGroup

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

private def finiteUnitsFromFibres
    (y : ∀ v : HeightOneSpectrum (𝓞 K), ∀ w : finitePlacesAbove L v, (w.val.adicCompletion L)ˣ)
    (w : HeightOneSpectrum (𝓞 L)) : (w.adicCompletion L)ˣ :=
  y (w.under (𝓞 K)) ⟨w, (mem_finitePlacesAbove L _ w).mpr ⟨rfl⟩⟩

private theorem finiteUnitsFromFibres_apply
    (y : ∀ v : HeightOneSpectrum (𝓞 K), ∀ w : finitePlacesAbove L v, (w.val.adicCompletion L)ˣ)
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) (h : w ∈ finitePlacesAbove L v) :
    finiteUnitsFromFibres y w = y v ⟨w, h⟩ := by
  have hv := (finitePlace_under_eq_iff w v).mpr ((mem_finitePlacesAbove L v w).mp h)
  subst v
  rfl

private def infiniteUnitsFromFibres
    (y : ∀ v : InfinitePlace K, ∀ w : infinitePlacesAbove L v, w.val.Completionˣ)
    (w : InfinitePlace L) : w.Completionˣ :=
  y (w.comap (algebraMap K L)) ⟨w, (mem_infinitePlacesAbove L _ w).mpr ⟨rfl⟩⟩

private theorem infiniteUnitsFromFibres_apply
    (y : ∀ v : InfinitePlace K, ∀ w : infinitePlacesAbove L v, w.val.Completionˣ)
    (v : InfinitePlace K) (w : InfinitePlace L) (h : w ∈ infinitePlacesAbove L v) :
    infiniteUnitsFromFibres y w = y v ⟨w, h⟩ := by
  letI := (mem_infinitePlacesAbove L v w).mp h
  have hv := InfinitePlace.LiesOver.comap_eq w v
  subst v
  rfl

/-- Assemble local norm preimages with integral components away from a finite set. -/
theorem exists_ideleNorm_preimage_integralOutside (x : IdeleGroup K)
    {T : Set (HeightOneSpectrum (𝓞 L))} (hT : T.Finite)
    (hf : ∀ v : HeightOneSpectrum (𝓞 K),
      ∃ y : ∀ w : finitePlacesAbove L v, (w.val.adicCompletion L)ˣ,
        (∀ w, w.val ∉ T → y w ∈ (Submonoid.ofClass (w.val.adicCompletionIntegers L)).units) ∧
          finiteLocalNorm L v y = finiteProj v x)
    (hi : ∀ v : InfinitePlace K, infiniteProj v x ∈ (infiniteLocalNorm L v).range) :
    ∃ y : IdeleGroup L, ideleNorm y = x ∧
      ∀ w ∉ T, finiteProj w y ∈ (Submonoid.ofClass (w.adicCompletionIntegers L)).units := by
  choose yf hf hf' using hf
  choose yi hi using hi
  have hf₀ (w : HeightOneSpectrum (𝓞 L)) (hw : w ∉ T) :
      finiteUnitsFromFibres yf w ∈ (Submonoid.ofClass (w.adicCompletionIntegers L)).units :=
    hf (w.under (𝓞 K)) ⟨w, (mem_finitePlacesAbove L _ w).mpr ⟨rfl⟩⟩ hw
  let y := ofLocalUnits ⟨finiteUnitsFromFibres yf, hT.eventually_cofinite_notMem.mono hf₀⟩
    (infiniteUnitsFromFibres yi)
  refine ⟨y, ext_of_localUnits (fun v => ?_) (fun w => ?_), fun w hw => ?_⟩
  · rw [finiteProj_ideleNorm, ← hf' v]
    apply congrArg (finiteLocalNorm L v)
    funext w
    exact (finiteProj_ofLocalUnits _ _ _).trans (finiteUnitsFromFibres_apply yf v w.val w.2)
  · rw [infiniteProj_ideleNorm, ← hi w]
    apply congrArg (infiniteLocalNorm L w)
    funext v
    exact (infiniteProj_ofLocalUnits _ _ _).trans (infiniteUnitsFromFibres_apply yi w v.val v.2)
  · rw [show finiteProj w y = finiteUnitsFromFibres yf w from finiteProj_ofLocalUnits _ _ _]
    exact hf₀ w hw

theorem mem_range_ideleNorm_of_localIntegralPreimages (x : IdeleGroup K)
    (hf : ∀ v : HeightOneSpectrum (𝓞 K),
      ∃ y : ∀ w : finitePlacesAbove L v, (w.val.adicCompletion L)ˣ,
        (∀ w, y w ∈ (Submonoid.ofClass (w.val.adicCompletionIntegers L)).units) ∧
          finiteLocalNorm L v y = finiteProj v x)
    (hi : ∀ v : InfinitePlace K, infiniteProj v x ∈ (infiniteLocalNorm L v).range) :
    x ∈ (ideleNorm (K := K) (L := L)).range := by
  obtain ⟨y, hy, -⟩ := exists_ideleNorm_preimage_integralOutside x Set.finite_empty
    (fun v => by
      obtain ⟨t, ht, hN⟩ := hf v
      exact ⟨t, fun w _ => ht w, hN⟩) hi
  exact ⟨y, hy⟩

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.mem_range_ideleNorm_of_localIntegralPreimages
