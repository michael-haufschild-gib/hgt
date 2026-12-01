import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.AdditiveCohomologyMaps
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisUnitCohomologyOne
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisFiniteUnitInflation

/-! Kummer exactness identifies second cohomology of roots of unity with torsion in unit cohomology. -/

namespace GroundTheory.ProfCoh

open CategoryTheory

section Exact

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable {S : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃] (hS : S.ShortExact)

include hS in

theorem cohomologyMap_f_injective_of_subsingleton (i : ℕ)
    (h : Subsingleton (cohomology S.X₃ i)) : Function.Injective (cohomologyMap S.f (i + 1)).hom := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 (cohomology_exact₁ hS i (i + 1) rfl) x
    hx
  rw [← hy, Subsingleton.elim y 0]
  exact map_zero _

include hS in

theorem exists_cohomologyMap_f_eq (i : ℕ) (y : cohomology S.X₂ i)
    (hy : (cohomologyMap S.g i).hom y = 0) : ∃ x, (cohomologyMap S.f i).hom x = y :=
  (ShortComplex.moduleCat_exact_iff _).1 (cohomology_exact₂ hS i) y hy

theorem cohomologyMap_g_cohomologyMap_f_apply (i : ℕ) (x : cohomology S.X₁ i) :
    (cohomologyMap S.g i).hom ((cohomologyMap S.f i).hom x) = 0 :=
  congrArg (fun φ => φ.hom x) (cohomologyMap_f_comp_g (S := S) i)

end Exact

section H2

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]

noncomputable def galoisBrauerGroupTorsion (n : ℕ) : AddSubgroup (galoisBrauerGroup K L) :=
  (nsmulAddMonoidHom (α := galoisBrauerGroup K L) n).ker

theorem cohomologyMap_kummerSequence_g_apply (n i : ℕ) (y : cohomology (galUnits.{0} K L) i) :
    (cohomologyMap (kummerSequence K L n).g i).hom y = n • y :=
  cohomologyMap_nsmul_id_apply (galUnits.{0} K L) n i y

variable [IsSepClosure K L] {n : ℕ} (hn : (n : K) ≠ 0)

noncomputable def kummerH2Hom :
    cohomology (galRootsOfUnity.{0} K L n) 2 →+ galoisBrauerGroupTorsion (K := K) (L := L) n :=
  AddMonoidHom.codRestrict (cohomologyMap (kummerSequence K L n).f 2).hom.toAddMonoidHom _
    fun x => (cohomologyMap_kummerSequence_g_apply n 2 _).symm.trans
      (cohomologyMap_g_cohomologyMap_f_apply 2 x)

include hn in
theorem kummerH2Hom_bijective : Function.Bijective (kummerH2Hom (K := K) (L := L) (n := n)) := by
  have hS := kummerSequence_shortExact (L := L) n hn
  constructor
  · intro x y h
    exact cohomologyMap_f_injective_of_subsingleton hS 1
      (subsingleton_cohomology_one_galUnits (K := K) (L := L)) (congrArg Subtype.val h)
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := exists_cohomologyMap_f_eq hS 2 y
      ((cohomologyMap_kummerSequence_g_apply n 2 y).trans hy)
    exact ⟨x, Subtype.ext hx⟩

noncomputable def kummerH2Equiv :
    cohomology (galRootsOfUnity.{0} K L n) 2 ≃+ galoisBrauerGroupTorsion (K := K) (L := L) n :=
  AddEquiv.ofBijective _ (kummerH2Hom_bijective hn)

end H2
end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.kummerH2Equiv
