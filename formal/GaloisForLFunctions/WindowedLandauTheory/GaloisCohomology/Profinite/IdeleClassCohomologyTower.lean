import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.FixedIdeleClassDescent
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisTowerInflationExactness

/-! Fixed idele classes identify the quotient invariants in a Galois
tower. Inflation–restriction propagates the first-cohomology vanishing
and the divisibility bound in degree two. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory CategoryTheory.Limits NumberField GlobalTheory.Reciprocity

variable (K F M : Type) [Field K] [NumberField K] [Field F] [NumberField F] [Field M]
  [NumberField M] [Algebra K F] [Algebra K M] [Algebra F M] [IsScalarTower K F M]
  [Normal K F] [IsGalois K M]

local notation "r" => AlgEquiv.restrictNormalHom (F := K) (K₁ := M) F
local notation "N" => galFixing K F M

def classFixingCohomologyIso (n : ℕ) :
    groupCohomology (ideleClassRep F M) n ≅
      groupCohomology (Rep.res (Subgroup.subtype N) (ideleClassRep K M)) n :=
  groupCohomology.mapIso (galFixingEquiv K F M) (LinearEquiv.refl _ _)
    (fun _ => LinearMap.ext fun _ => rfl) n

private theorem smul_ideleClass_extension_restrictNormal (σ : Gal(M/K)) (c : IdeleClassGroup F) :
    σ • IdeleClassGroup.extension F M c = IdeleClassGroup.extension F M (r σ • c) :=
  IdeleClassGroup.equivOfRingEquiv_extension (r σ).toRingEquiv σ.toRingEquiv
    (fun a => AlgEquiv.restrictNormal_commutes σ F a) c

def ideleClassTowerHom : Rep.res r (ideleClassRep K F) ⟶ ideleClassRep K M :=
  Rep.ofHom ⟨(IdeleClassGroup.extension F M).toAdditive.toIntLinearMap, fun g =>
    LinearMap.ext fun x => congrArg Additive.ofMul
      (smul_ideleClass_extension_restrictNormal K F M g x.toMul).symm⟩

private theorem exists_classQuotientCohomologyIso (n : ℕ) :
    ∃ e : groupCohomology (ideleClassRep K F) n ≅
        groupCohomology ((ideleClassRep K M).quotientToInvariants N) n,
      groupCohomology.map r (ideleClassTowerHom K F M) n =
        e.hom ≫ GroundTheory.GroupCoh.inflation (ideleClassRep K M) N n := by
  refine exists_cohomologyIso_comp_inflation r (AlgEquiv.restrictNormalHom_surjective M)
    (ideleClassTowerHom K F M) IdeleClassGroup.extension_injective ?_ n
  intro a ha
  letI : IsGalois F M := IsGalois.tower_top_of_isGalois K F M
  let c : IdeleClassGroup M := Additive.toMul a
  have hfix (g : Gal(M/F)) : g • c = c :=
    congrArg (Additive.toMul : Additive (IdeleClassGroup M) → IdeleClassGroup M)
      (ha (galFixingEquiv K F M g).val (galFixingEquiv K F M g).2)
  obtain ⟨b, hb⟩ := exists_ideleClass_extension_of_fixed c hfix
  exact ⟨Additive.ofMul b, congrArg Additive.ofMul hb⟩

variable {K F M}

theorem isZero_groupCohomology_one_ideleClassRep_of_tower
    (hF : IsZero (groupCohomology (ideleClassRep K F) 1))
    (hM : IsZero (groupCohomology (ideleClassRep F M) 1)) :
    IsZero (groupCohomology (ideleClassRep K M) 1) := by
  obtain ⟨e, -⟩ := exists_classQuotientCohomologyIso K F M 1
  have hS := hM.of_iso (classFixingCohomologyIso K F M 1).symm
  have hQ := hF.of_iso e.symm
  have hex := GroundTheory.GroupCoh.range_inflation_eq_ker_restriction (A := ideleClassRep K M)
    (S := N) one_ne_zero fun i hi hi1 => absurd hi1 (by omega)
  rw [ModuleCat.isZero_iff_subsingleton] at hS hQ ⊢
  have hzero (x : groupCohomology (ideleClassRep K M) 1) : x = 0 := by
    have hx : x ∈ LinearMap.ker (GroundTheory.GroupCoh.restriction (ideleClassRep K M) N 1).hom :=
      LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
    rw [← hex] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [Subsingleton.elim y 0, map_zero]
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

theorem natCard_groupCohomology_two_ideleClassRep_dvd_of_tower
    (hM1 : IsZero (groupCohomology (ideleClassRep F M) 1))
    (hM2 : Nat.card (groupCohomology (ideleClassRep F M) 2) ∣ Module.finrank F M)
    (hF2 : Nat.card (groupCohomology (ideleClassRep K F) 2) ∣ Module.finrank K F) :
    Nat.card (groupCohomology (ideleClassRep K M) 2) ∣ Module.finrank K M := by
  obtain ⟨e, -⟩ := exists_classQuotientCohomologyIso K F M 2
  have h1 := hM1.of_iso (classFixingCohomologyIso K F M 1).symm
  have hinj := GroundTheory.GroupCoh.inflation_two_injective (A := ideleClassRep K M) (S := N) h1
  have hex := GroundTheory.GroupCoh.range_inflation_two_eq_ker_restriction
    (A := ideleClassRep K M) (S := N) h1
  let res := (GroundTheory.GroupCoh.restriction (ideleClassRep K M) N 2).hom
  let infl := (GroundTheory.GroupCoh.inflation (ideleClassRep K M) N 2).hom
  have hcard : Nat.card (groupCohomology (ideleClassRep K M) 2) =
      Nat.card (LinearMap.range res) * Nat.card (LinearMap.ker res) := by
    rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker res),
      Nat.card_congr (LinearMap.quotKerEquivRange res).toEquiv, mul_comm]
  have hker : Nat.card (LinearMap.ker res) =
      Nat.card (groupCohomology (ideleClassRep K F) 2) := by
    change Nat.card (LinearMap.ker res) = _
    rw [← show LinearMap.range infl = LinearMap.ker res from hex,
      ← Nat.card_congr (LinearEquiv.ofInjective infl hinj).toEquiv]
    exact (Nat.card_congr e.toLinearEquiv.toEquiv).symm
  have hrange : Nat.card (LinearMap.range res) ∣ Nat.card (groupCohomology (ideleClassRep F M) 2) := by
    rw [Nat.card_congr (classFixingCohomologyIso K F M 2).toLinearEquiv.toEquiv]
    exact AddSubgroup.card_addSubgroup_dvd_card (LinearMap.range res).toAddSubgroup
  rw [hcard, hker, ← Module.finrank_mul_finrank K F M, mul_comm (Module.finrank K F)]
  exact Nat.mul_dvd_mul (hrange.trans hM2) hF2

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.isZero_groupCohomology_one_ideleClassRep_of_tower
#print axioms GroundTheory.ProfCoh.natCard_groupCohomology_two_ideleClassRep_dvd_of_tower
