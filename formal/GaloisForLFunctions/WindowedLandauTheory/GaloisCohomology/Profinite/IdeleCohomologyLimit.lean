import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IdeleLevelCochainMaps
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FilteredHomology

/-! Continuous idele cohomology is the filtered colimit of its finite levels. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory CategoryTheory.Limits GroundTheory.Global FiniteSubfield

variable (K : FiniteSubfield)

instance ideleLevelCochainsInfl_mono (p : GLevel K) : Mono (ideleLevelCochainsInfl p) :=
  HomologicalComplex.mono_of_mono_f _ fun n =>
    (ModuleCat.mono_iff_injective _).2 (ideleLevelCochainsInfl_injective p n)

def ideleLevelCochains : GLevel K ⥤ CochainComplex (ModuleCat ℤ) ℕ where
  obj p := cochainsComplex (finiteIdeleRep K.1 p.1.1)
  map f := ideleLevelCochainsMap (leOfHom f)
  map_id p := by
    apply (cancel_mono (ideleLevelCochainsInfl p)).1
    rw [Category.id_comp, ideleLevelCochainsMap_comp_ideleLevelCochainsInfl]
  map_comp {p q r} f g := by
    apply (cancel_mono (ideleLevelCochainsInfl r)).1
    rw [Category.assoc, ideleLevelCochainsMap_comp_ideleLevelCochainsInfl,
      ideleLevelCochainsMap_comp_ideleLevelCochainsInfl,
      ideleLevelCochainsMap_comp_ideleLevelCochainsInfl]

def ideleLevelCochainsCocone : Cocone (ideleLevelCochains K) where
  pt := cochainsComplex (ideleLimitRep K)
  ι :=
    { app p := ideleLevelCochainsInfl p
      naturality _ _ f := (ideleLevelCochainsMap_comp_ideleLevelCochainsInfl (leOfHom f)).trans
        (Category.comp_id _).symm }

private theorem ideleLevelCochainsKernel (i : ℕ) (p : GLevel K)
    (y : ((ideleLevelCochains K).obj p).X i)
    (hy : (((ideleLevelCochainsCocone K).ι.app p).f i).hom y = 0) :
    ∃ (q : GLevel K) (f : p ⟶ q), (((ideleLevelCochains K).map f).f i).hom y = 0 := by
  have hy' : y = 0 := ideleLevelCochainsInfl_injective p i (hy.trans (map_zero _).symm)
  refine ⟨p, 𝟙 p, ?_⟩
  rw [hy', map_zero]

abbrev ideleLevelInfl {K : FiniteSubfield} (p : GLevel K) (n : ℕ) :
    cohomology (finiteIdeleRep K.1 p.1.1) n ⟶ cohomology (ideleLimitRep K) n :=
  HomologicalComplex.homologyMap (ideleLevelCochainsInfl p) n

/-- Homology of the absolute idele complex is the filtered colimit of the finite levels. -/
def isColimit_ideleLevelCohomology (n : ℕ) :
    IsColimit ((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) n).mapCocone
      (ideleLevelCochainsCocone K)) :=
  isColimitHomologyMapCocone (ideleLevelCochainsCocone K) n
    (fun i => exists_ideleLevelCochains_eq i) (ideleLevelCochainsKernel K)

variable {K}

theorem exists_ideleLevelInfl_eq (n : ℕ) (x : cohomology (ideleLimitRep K) n) :
    ∃ (p : GLevel K) (y : cohomology (finiteIdeleRep K.1 p.1.1) n),
      (ideleLevelInfl p n).hom y = x :=
  exists_homologyMap_eq_of_cocone (ideleLevelCochainsCocone K) n
    (exists_ideleLevelCochains_eq n) (ideleLevelCochainsKernel K _) x

theorem exists_ideleLevelTransition_eq_zero (n : ℕ) (p : GLevel K)
    (y : cohomology (finiteIdeleRep K.1 p.1.1) n) (hy : (ideleLevelInfl p n).hom y = 0) :
    ∃ (q : GLevel K) (h : p ≤ q),
      (HomologicalComplex.homologyMap (ideleLevelCochainsMap h) n).hom y = 0 := by
  obtain ⟨q, f, hf⟩ := exists_homologyMap_map_eq_zero_of_cocone (ideleLevelCochainsCocone K) n
    (exists_ideleLevelCochains_eq _) (ideleLevelCochainsKernel K n) p y hy
  exact ⟨q, leOfHom f, hf⟩

end GroundTheory.ProfCoh
