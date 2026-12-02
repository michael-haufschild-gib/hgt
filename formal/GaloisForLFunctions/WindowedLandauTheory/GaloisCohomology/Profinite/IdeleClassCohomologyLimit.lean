import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IdeleClassCochainDescent
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FilteredHomology

/-! Continuous idele-class cohomology is the filtered colimit of its finite levels. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory CategoryTheory.Limits GroundTheory.Global FiniteSubfield

variable (K : FiniteSubfield)

instance classLevelCochainsInfl_mono (p : GLevel K) : Mono (classLevelCochainsInfl p) :=
  HomologicalComplex.mono_of_mono_f _ fun n =>
    (ModuleCat.mono_iff_injective _).2 (classLevelCochains_injective p n)

def classLevelCochains : GLevel K ⥤ CochainComplex (ModuleCat ℤ) ℕ where
  obj p := cochainsComplex (ideleClassRep K.1 p.1.1)
  map f := classLevelCochainsMap (leOfHom f)
  map_id p := by
    apply (cancel_mono (classLevelCochainsInfl p)).1
    rw [Category.id_comp, classLevelCochainsMap_comp_classLevelCochainsInfl]
  map_comp {p q r} f g := by
    apply (cancel_mono (classLevelCochainsInfl r)).1
    rw [Category.assoc, classLevelCochainsMap_comp_classLevelCochainsInfl,
      classLevelCochainsMap_comp_classLevelCochainsInfl,
      classLevelCochainsMap_comp_classLevelCochainsInfl]

def classLevelCochainsCocone : Cocone (classLevelCochains K) where
  pt := cochainsComplex (classLimitRep K)
  ι :=
    { app p := classLevelCochainsInfl p
      naturality _ _ f := (classLevelCochainsMap_comp_classLevelCochainsInfl (leOfHom f)).trans
        (Category.comp_id _).symm }

private theorem classLevelCochainsKernel (i : ℕ) (p : GLevel K)
    (y : ((classLevelCochains K).obj p).X i)
    (hy : (((classLevelCochainsCocone K).ι.app p).f i).hom y = 0) :
    ∃ (q : GLevel K) (f : p ⟶ q), (((classLevelCochains K).map f).f i).hom y = 0 := by
  have hy' : y = 0 := classLevelCochains_injective p i (hy.trans (map_zero _).symm)
  refine ⟨p, 𝟙 p, ?_⟩
  rw [hy', map_zero]

variable {K}

theorem exists_classLevelInfl_eq (n : ℕ) (x : cohomology (classLimitRep K) n) :
    ∃ (p : GLevel K) (y : cohomology (ideleClassRep K.1 p.1.1) n),
      (classLevelInfl K p.1 n).hom y = x :=
  exists_homologyMap_eq_of_cocone (classLevelCochainsCocone K) n
    (exists_classLevelCochains_eq n) (classLevelCochainsKernel K _) x

theorem exists_classLevelTransition_eq_zero (n : ℕ) (p : GLevel K)
    (y : cohomology (ideleClassRep K.1 p.1.1) n) (hy : (classLevelInfl K p.1 n).hom y = 0) :
    ∃ (q : GLevel K) (h : p ≤ q),
      (HomologicalComplex.homologyMap (classLevelCochainsMap h) n).hom y = 0 := by
  obtain ⟨q, f, hf⟩ := exists_homologyMap_map_eq_zero_of_cocone (classLevelCochainsCocone K) n
    (exists_classLevelCochains_eq _) (classLevelCochainsKernel K n) p y hy
  exact ⟨q, leOfHom f, hf⟩

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.exists_classLevelInfl_eq
#print axioms GroundTheory.ProfCoh.exists_classLevelTransition_eq_zero
