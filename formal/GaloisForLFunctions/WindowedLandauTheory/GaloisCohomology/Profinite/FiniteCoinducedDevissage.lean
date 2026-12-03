import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CohomologyDualityNaturality
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousBocksteinSequence
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousOpenCoinduction

/-! Finite modules embed in a finite sum of coinduced cyclic modules. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory Limits MonoidalCategory

universe u

attribute [local instance 2000] Rep.hV2

section Biproduct

variable {k G : Type u} [CommRing k] [Group G]

instance hasFiniteBiproducts_rep : HasFiniteBiproducts (Rep.{u} k G) :=
  HasFiniteBiproducts.of_hasFiniteProducts

theorem biproduct_eq_sum {J : Type} [Fintype J] (X : J → Rep.{u} k G) (x : ((⨁ X : Rep.{u} k G) : Type u)) :
    x = ∑ j, (biproduct.ι X j).hom ((biproduct.π X j).hom x) :=
  calc x = (𝟙 (⨁ X) : ⨁ X ⟶ ⨁ X).hom x := rfl
    _ = (∑ j, biproduct.π X j ≫ biproduct.ι X j : ⨁ X ⟶ ⨁ X).hom x := by
      rw [biproduct.total (f := X)]
    _ = _ := by
      rw [Rep.sum_hom, Representation.IntertwiningMap.sum_apply]
      rfl

instance finite_biproduct {J : Type} [Fintype J] (X : J → Rep.{u} k G) [∀ j, Finite (X j)] :
    Finite ((⨁ X : Rep.{u} k G) : Type u) :=
  Finite.of_injective (fun x : ((⨁ X : Rep.{u} k G) : Type u) => fun j => (biproduct.π X j).hom x) fun x y hxy => by
    rw [biproduct_eq_sum X x, biproduct_eq_sum X y]
    exact Finset.sum_congr rfl fun j _ => congrArg (biproduct.ι X j).hom (congrFun hxy j)

variable [TopologicalSpace G] [IsTopologicalGroup G]

instance isDiscreteRep_biproduct {J : Type} [Fintype J] (X : J → Rep.{u} k G)
    [∀ j, IsDiscreteRep (X j)] : IsDiscreteRep (⨁ X) := by
  refine ⟨fun x => Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_⟩
  apply Filter.mem_of_superset (Filter.iInter_mem.2 fun j =>
    (isOpen_stabilizer (X j) ((biproduct.π X j).hom x)).mem_nhds (one_mem _))
  intro g hg
  have hg' := Set.mem_iInter.1 hg
  change (⨁ X : Rep.{u} k G).ρ g x = x
  conv_lhs => rw [biproduct_eq_sum X ((⨁ X : Rep.{u} k G).ρ g x)]
  conv_rhs => rw [biproduct_eq_sum X x]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Rep.hom_comm_apply]
  exact congrArg (biproduct.ι X j).hom (hg' j)

theorem bijective_dualityMap_biproduct (D : Rep.{u} k G) [IsDiscreteRep D] {n : ℕ} {J : Type}
    [Fintype J] (X : J → Rep.{u} k G) [∀ j, IsDiscreteRep (X j)] [∀ j, Finite (X j)] {r s : ℕ}
    (h : r + s = 2) (t : cohomology D 2 →+ ZMod n)
    (hX : ∀ j, Function.Bijective (dualityMap D h t (X j))) :
    Function.Bijective (dualityMap D h t (⨁ X)) :=
  bijective_dualityMap_of_sum D h t X (⨁ X) (biproduct.ι X) (biproduct.π X)
    (biproduct.total (f := X)) hX

theorem injective_dualityMap_biproduct (D : Rep.{u} k G) [IsDiscreteRep D] {n : ℕ} {J : Type}
    [Fintype J] (X : J → Rep.{u} k G) [∀ j, IsDiscreteRep (X j)] [∀ j, Finite (X j)] {r s : ℕ}
    (h : r + s = 2) (t : cohomology D 2 →+ ZMod n)
    (hX : ∀ j, Function.Injective (dualityMap D h t (X j))) :
    Function.Injective (dualityMap D h t (⨁ X)) :=
  injective_dualityMap_of_sum D h t X (⨁ X) (biproduct.ι X) (biproduct.π X)
    (biproduct.total (f := X)) hX

end Biproduct

section Embedding

variable {k Γ : Type u} [CommRing k] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

/-- The common stabilizer of a finite discrete module is open. -/
def fixingOpenSubgroup (M : Rep.{u} k Γ) [IsDiscreteRep M] [Finite M] : OpenSubgroup Γ where
  toSubgroup := ⨅ m : M, stabilizer M.ρ m
  isOpen' := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    rw [Subgroup.coe_iInf]
    exact Filter.iInter_mem.2 fun m => (isOpen_stabilizer M m).mem_nhds (one_mem _)

theorem fixingOpenSubgroup_apply (M : Rep.{u} k Γ) [IsDiscreteRep M] [Finite M] {w : Γ}
    (hw : w ∈ fixingOpenSubgroup M) (m : M) : M.ρ w m = m := by
  have : w ∈ ⨅ m : M, stabilizer M.ρ m := hw
  rw [Subgroup.mem_iInf] at this
  exact this m

variable {n : ℕ}

def charHom (W : Subgroup Γ) (M : Rep.{u} (ULift.{u} ℤ) Γ) (hW : ∀ w ∈ W, ∀ m : M, M.ρ w m = m)
    (χ : M →+ ZMod n) : Rep.res W.subtype M ⟶ zmodRep.{u} W n :=
  Rep.ofHom ⟨(uliftIntLinearEquivAddHom (Rep.res W.subtype M) (zmodRep.{u} W n)).symm
    ((AddEquiv.ulift : ULift.{u} (ZMod n) ≃+ ZMod n).symm.toAddMonoidHom.comp χ), fun w => by
      refine LinearMap.ext fun m => ?_
      change ULift.up (χ (M.ρ w m)) = ULift.up (χ m)
      rw [hW w w.2 m]⟩

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
theorem charHom_hom_apply (W : Subgroup Γ) (M : Rep.{u} (ULift.{u} ℤ) Γ)
    (hW : ∀ w ∈ W, ∀ m : M, M.ρ w m = m) (χ : M →+ ZMod n) (m : M) :
    (charHom W M hW χ).hom m = (ULift.up (χ m) : zmodRep.{u} W n) :=
  rfl

/-- Characters separating the points of a finite module give an equivariant embedding into coinduced modules. -/
theorem exists_injective_biproduct_coind [NeZero n] (M : Rep.{u} (ULift.{u} ℤ) Γ)
    [IsDiscreteRep M] [Finite M] (hM : ∀ m : M, n • m = 0) :
    ∃ (W : OpenSubgroup Γ) (J : Type) (_ : Fintype J)
      (i : M ⟶ ⨁ fun _ : J => Rep.coind (W : Subgroup Γ).subtype (zmodRep.{u} (W : Subgroup Γ) n)),
      Function.Injective i.hom := by
  let W := fixingOpenSubgroup M
  have hW : ∀ w ∈ (W : Subgroup Γ), ∀ m : M, M.ρ w m = m :=
    fun w hw m => fixingOpenSubgroup_apply M hw m
  let e := (Finite.equivFin (M →+ ZMod n)).symm
  let F : ∀ _ : Fin (Nat.card (M →+ ZMod n)),
      M ⟶ Rep.coind (W : Subgroup Γ).subtype (zmodRep.{u} (W : Subgroup Γ) n) :=
    fun j => Rep.resCoindToHom (W : Subgroup Γ).subtype M _ (charHom (W : Subgroup Γ) M hW (e j))
  refine ⟨W, Fin (Nat.card (M →+ ZMod n)), inferInstance, biproduct.lift F, ?_⟩
  intro a b hab
  by_contra hne
  obtain ⟨χ, hχ⟩ := zmod_exists_apply_ne_zero hM (sub_ne_zero.2 hne)
  apply hχ
  have hj := congrArg (biproduct.π (fun _ : Fin (Nat.card (M →+ ZMod n)) =>
    Rep.coind (W : Subgroup Γ).subtype (zmodRep.{u} (W : Subgroup Γ) n)) (e.symm χ)).hom hab
  change (biproduct.lift F ≫ biproduct.π _ (e.symm χ)).hom a =
    (biproduct.lift F ≫ biproduct.π _ (e.symm χ)).hom b at hj
  rw [biproduct.lift_π] at hj
  have h1 := congrArg (fun f => ULift.down (f.1 1 : ULift.{u} (ZMod n))) hj
  simp only [F, Rep.resCoindToHom_hom_apply_coe, map_one, Module.End.one_apply,
    Equiv.apply_symm_apply] at h1
  rw [charHom_hom_apply, charHom_hom_apply] at h1
  change χ a = χ b at h1
  rw [map_sub, h1, sub_self]

end Embedding

end GroundTheory.ProfCoh
