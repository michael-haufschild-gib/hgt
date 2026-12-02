import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.RestrictedIdeleGaloisActions
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CohomologyOfSubrepresentationUnion

/-! A finite Galois cohomology class with idele coefficients is represented by a cocycle integral outside a finite set of places of the base field. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory NumberField IsDedekindDomain GlobalTheory.Reciprocity GaloisForLFunctions
open IdeleGroup

attribute [local instance] primeMulAction

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

local notation "G" => Gal(L/K)
local notation "PlaceF" => HeightOneSpectrum (𝓞 K)

def restrictedIdeleSubmodule (S : Finset PlaceF) : Submodule ℤ (finiteIdeleRep K L) :=
  (sIdeles (galoisPrimesAbove K L S : Set _)).toAddSubgroup.toIntSubmodule

theorem restrictedIdeleSubmodule_mono : Monotone (restrictedIdeleSubmodule K L) := by
  intro S T h x hx
  change Additive (IdeleGroup L) at x
  change ∀ w ∉ galoisPrimesAbove K L S, ord w x.toMul = 0 at hx
  change ∀ w ∉ galoisPrimesAbove K L T, ord w x.toMul = 0
  intro w hw
  exact hx w (fun hs => hw (h hs))

theorem restrictedIdeleSubmodule_stable (S : Finset PlaceF) (σ : G) :
    restrictedIdeleSubmodule K L S ≤
      (restrictedIdeleSubmodule K L S).comap ((finiteIdeleRep K L).ρ σ) :=
  by
    intro x hx
    change Additive (IdeleGroup L) at x
    change (σ • x.toMul : IdeleGroup L) ∈ sIdeles (galoisPrimesAbove K L S : Set _)
    exact galois_smul_mem_sIdeles (galoisPrimesAbove K L S) σ hx

theorem exists_mem_restrictedIdeleSubmodule (x : finiteIdeleRep K L) :
    ∃ S, x ∈ restrictedIdeleSubmodule K L S := by
  classical
  let T : Set PlaceF := (fun w : HeightOneSpectrum (𝓞 L) => w.under (𝓞 K)) ''
    {w | ord w x.toMul ≠ 0}
  have hT : T.Finite := (Filter.eventually_cofinite.1 (eventually_ord_eq_zero x.toMul)).image _
  refine ⟨hT.toFinset, fun w hw => ?_⟩
  by_contra hn
  exact hw (hT.mem_toFinset.2 ⟨w, hn, rfl⟩)

abbrev restrictedIdeleRep (S : Finset PlaceF) : Rep ℤ G :=
  (finiteIdeleRep K L).subrepresentation (restrictedIdeleSubmodule K L S)
    (restrictedIdeleSubmodule_stable K L S)

local instance : DiscreteTopology G :=
  krullTopology_discreteTopology_of_finiteDimensional K L

local instance (A : Rep ℤ G) : IsDiscreteRep A := ⟨fun _ => isOpen_discrete _⟩

theorem exists_restrictedIdeleCohomology_eq (n : ℕ) (S₀ : Finset PlaceF)
    (x : cohomology (finiteIdeleRep K L) n) :
    ∃ S, S₀ ⊆ S ∧ ∃ y : cohomology (restrictedIdeleRep K L S) n,
      (cohomologyMap (Rep.subtype (finiteIdeleRep K L) (restrictedIdeleSubmodule K L S)
        (restrictedIdeleSubmodule_stable K L S)) n).hom y = x := by
  classical
  obtain ⟨S, y, hy⟩ := exists_cohomologyMap_subtype_eq (finiteIdeleRep K L)
    (restrictedIdeleSubmodule K L) (restrictedIdeleSubmodule_mono K L)
    (restrictedIdeleSubmodule_stable K L) (exists_mem_restrictedIdeleSubmodule K L) n x
  have hST : S ⊆ S ∪ S₀ := Finset.subset_union_left
  let f := subrepInclusion (finiteIdeleRep K L) (restrictedIdeleSubmodule K L)
    (restrictedIdeleSubmodule_mono K L) (restrictedIdeleSubmodule_stable K L) hST
  refine ⟨S ∪ S₀, Finset.subset_union_right, (cohomologyMap f n).hom y, ?_⟩
  rw [← ModuleCat.comp_apply, ← cohomologyMap_comp, subrepInclusion_comp_subtype]
  exact hy

end GroundTheory.ProfCoh
