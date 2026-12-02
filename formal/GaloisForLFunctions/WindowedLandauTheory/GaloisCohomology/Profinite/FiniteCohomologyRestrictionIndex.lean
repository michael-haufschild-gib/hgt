import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CohomologyShapiroEvaluation
import Mathlib.RepresentationTheory.FiniteIndex
import Mathlib.GroupTheory.Sylow

/-! Restriction to a finite-index subgroup has kernel killed by the
index. Shapiro identifies restriction with the coinduction unit, and
the induced trace after the unit is the sum over cosets. -/

namespace GroundTheory.GroupCoh

open CategoryTheory Limits Rep

universe u

variable {k G : Type u} [CommRing k] [Group G]

section Trace

variable (S : Subgroup G) [S.FiniteIndex] [DecidableRel (QuotientGroup.rightRel S)]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

omit [S.FiniteIndex] [DecidableRel (QuotientGroup.rightRel S)] in

private theorem indResAdjunction_counit_app_hom_mk (A : Rep.{u} k G) (g : G) (a : A) :
    ((indResAdjunction k S.subtype).counit.app A).hom
      (Representation.IndV.mk S.subtype (res S.subtype A).ρ g a) = A.ρ g⁻¹ a := by
  let B := res S.subtype A
  let c : ind S.subtype B ⟶ A := (indResAdjunction k S.subtype).counit.app A
  have h := (indResHomEquiv S.subtype B A).apply_symm_apply (𝟙 B)
  have h₁ := congrArg (fun f : B ⟶ B => f.hom a) h
  change c.hom (Representation.IndV.mk S.subtype B.ρ 1 a) = a at h₁
  have hg : (ind S.subtype B).ρ g⁻¹ (Representation.IndV.mk S.subtype B.ρ 1 a) =
      Representation.IndV.mk S.subtype B.ρ g a := by
    change Representation.ind S.subtype B.ρ g⁻¹ _ = _
    rw [Representation.ind_mk, inv_inv, one_mul]
  change c.hom (Representation.IndV.mk S.subtype B.ρ g a) = _
  rw [← hg, Rep.hom_comm_apply, h₁]

private theorem unit_comp_indCoindIso_inv_comp_counit (A : Rep.{u} k G) :
    (resCoindAdjunction.{u, u} k S.subtype).unit.app A ≫ (indCoindIso (res S.subtype A)).inv ≫
      (indResAdjunction.{u} k S.subtype).counit.app A = S.index • 𝟙 A := by
  ext a
  let tr : ind S.subtype (res S.subtype A) ⟶ A :=
    (indResAdjunction k S.subtype).counit.app A
  let f : coind S.subtype (res S.subtype A) :=
    ((resCoindAdjunction.{u, u} k S.subtype).unit.app A).hom a
  change tr.hom.toLinearMap (coindToInd (res S.subtype A) f) = S.index • a
  rw [coindToInd_apply, map_sum]
  refine (Finset.sum_congr rfl (g := fun _ => a) fun x _ => ?_).trans ?_
  · induction x using Quotient.inductionOn with
    | h g =>
      rw [Quotient.liftOn_mk]
      change ((indResAdjunction k S.subtype).counit.app A).hom
        (Representation.IndV.mk S.subtype (res S.subtype A).ρ g (f.1 g)) = a
      rw [indResAdjunction_counit_app_hom_mk]
      change A.ρ g⁻¹ (A.ρ g a) = a
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  · rw [Finset.sum_const, Finset.card_univ]
    congr 1
    rw [← Nat.card_eq_fintype_card,
      Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel S)]
    rfl

end Trace

local instance groupCohomologyFunctor_additive (n : ℕ) :
    (groupCohomology.functor k G n).Additive :=
  inferInstanceAs ((groupCohomology.cochainsFunctor k G ⋙
    HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).Additive)

theorem index_smul_eq_zero_of_groupCohomology_res_eq_zero
    (S : Subgroup G) [S.FiniteIndex] (A : Rep k G) (n : ℕ)
    (x : groupCohomology A n)
    (hx : (groupCohomology.map S.subtype (𝟙 (res S.subtype A)) n).hom x = 0) :
    S.index • x = 0 := by
  classical
  let u : A ⟶ coind S.subtype (res S.subtype A) :=
    (resCoindAdjunction.{u, u} k S.subtype).unit.app A
  let ev := coindCohomologyEval S (res S.subtype A) n
  have he : (groupCohomology.functor k G n).map u ≫ ev =
      groupCohomology.map S.subtype (𝟙 (res S.subtype A)) n := by
    change groupCohomology.map (MonoidHom.id G) u n ≫
      groupCohomology.map S.subtype (coindEvalOne S (res S.subtype A)) n = _
    refine (groupCohomology.map_comp (MonoidHom.id G) S.subtype u _ n).symm.trans ?_
    apply groupCohomology.map_congr rfl
    apply LinearMap.ext
    intro a
    change A.ρ 1 a = a
    rw [map_one, Module.End.one_apply]
  haveI : IsIso ev := isIso_coindCohomologyEval S n _
  have hu : ((groupCohomology.functor k G n).map u).hom x = 0 := by
    apply (ModuleCat.mono_iff_injective ev).mp inferInstance
    change ev.hom (((groupCohomology.functor k G n).map u).hom x) = ev.hom 0
    rw [map_zero]
    exact (congrArg (fun f => f.hom x) he).trans hx
  let tr : coind S.subtype (res S.subtype A) ⟶ A := (indCoindIso (res S.subtype A)).inv ≫
    (indResAdjunction.{u} k S.subtype).counit.app A
  have ht : u ≫ tr = S.index • 𝟙 A :=
    unit_comp_indCoindIso_inv_comp_counit S A
  have hc : (groupCohomology.functor k G n).map u ≫
      (groupCohomology.functor k G n).map tr = S.index • 𝟙 (groupCohomology A n) := by
    rw [← CategoryTheory.Functor.map_comp, ht, CategoryTheory.Functor.map_nsmul]
    exact congrArg (S.index • ·) (CategoryTheory.Functor.map_id (groupCohomology.functor k G n) A)
  have h := congrArg (fun f => f.hom x) hc
  change ((groupCohomology.functor k G n).map tr).hom
    (((groupCohomology.functor k G n).map u).hom x) = S.index • x at h
  rw [hu, map_zero] at h
  exact h.symm

variable [Finite G]

theorem card_smul_groupCohomology_succ (A : Rep k G) (n : ℕ)
    (x : groupCohomology A (n + 1)) : Nat.card G • x = 0 := by
  let S : Subgroup G := ⊥
  haveI : Subsingleton S := ⟨fun a b =>
    Subtype.ext ((Subgroup.mem_bot.1 a.2).trans (Subgroup.mem_bot.1 b.2).symm)⟩
  have h0 := isZero_groupCohomology_succ_of_subsingleton
    (res S.subtype A) n
  rw [ModuleCat.isZero_iff_subsingleton] at h0
  have h := index_smul_eq_zero_of_groupCohomology_res_eq_zero S A (n + 1) x
    (Subsingleton.elim _ _)
  simpa only [S, Subgroup.index_bot] using h

/-- Restriction to one Sylow subgroup for each prime detects
positive-degree cohomology. -/
theorem eq_zero_of_forall_sylow_map_eq_zero (A : Rep k G) (n : ℕ)
    (x : groupCohomology A (n + 1))
    (h : ∀ p ∈ (Nat.card G).primeFactors, ∃ P : Sylow p G,
      (groupCohomology.map (P : Subgroup G).subtype (𝟙 _) (n + 1)).hom x = 0) :
    x = 0 := by
  by_contra hne
  have hm1 : addOrderOf x ≠ 1 := fun h1 => hne (AddMonoid.addOrderOf_eq_one_iff.1 h1)
  set q := (addOrderOf x).minFac
  have hq : q.Prime := Nat.minFac_prime hm1
  have hqG : q ∣ Nat.card G := (Nat.minFac_dvd _).trans
    (addOrderOf_dvd_of_nsmul_eq_zero (card_smul_groupCohomology_succ A n x))
  have hqmem : q ∈ (Nat.card G).primeFactors :=
    Nat.mem_primeFactors.2 ⟨hq, hqG, Nat.card_pos.ne'⟩
  obtain ⟨P, hP⟩ := h q hqmem
  have : Fact q.Prime := ⟨hq⟩
  have hkill := index_smul_eq_zero_of_groupCohomology_res_eq_zero
    (P : Subgroup G) A (n + 1) x hP
  exact P.not_dvd_index ((Nat.minFac_dvd _).trans (addOrderOf_dvd_of_nsmul_eq_zero hkill))

end GroundTheory.GroupCoh

#print axioms GroundTheory.GroupCoh.index_smul_eq_zero_of_groupCohomology_res_eq_zero
#print axioms GroundTheory.GroupCoh.eq_zero_of_forall_sylow_map_eq_zero
