import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.PAdicWittLattices.HeckeTower
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! A normal inclusion of levels gives a finite quotient acting
freely and transitively on each geometric fibre of the transition. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace UpperTheory.Gal.G3.Tower

variable {B : Scheme.{0}} {G : Type} [Group G] (X : Tower B G) {i j : X.ι}

theorem admitted_one (hle : X.K i ≤ X.K j) : X.admitted i j 1 :=
  ⟨one_mem _, fun u hu => by simpa only [one_mul, inv_one, mul_one] using hle hu⟩

theorem normal_subgroupOf
    (hn : ∀ k ∈ X.K j, ∀ u ∈ X.K i, k * u * k⁻¹ ∈ X.K i) :
    ((X.K i).subgroupOf (X.K j)).Normal :=
  ⟨fun u hu k => hn k.val k.2 u.val hu⟩

abbrev LevelGroup := X.K j ⧸ (X.K i).subgroupOf (X.K j)

theorem finite_levelGroup : Finite (X.LevelGroup (i := i) (j := j)) :=
  Nat.finite_of_card_ne_zero (X.idx i j)

private def normalLevelMap
    (hn : ∀ k ∈ X.K j, ∀ u ∈ X.K i, k * u * k⁻¹ ∈ X.K i) (k : X.K j) :
    X.Z i ⟶ X.Z i :=
  X.tr i i k.val (X.K_le j k.val k.2) (hn k.val k.2)

private theorem normalLevelMap_mul
    (hn : ∀ k ∈ X.K j, ∀ u ∈ X.K i, k * u * k⁻¹ ∈ X.K i) (a b : X.K j) :
    X.normalLevelMap hn a ≫ X.normalLevelMap hn b = X.normalLevelMap hn (b * a) :=
  X.tr_mul i i i a.val b.val _ _ _ _ _ _

private theorem normalLevelMap_identity
    (hn : ∀ k ∈ X.K j, ∀ u ∈ X.K i, k * u * k⁻¹ ∈ X.K i) {k : X.K j}
    (hk : k.val ∈ X.K i) : X.normalLevelMap hn k = 𝟙 _ :=
  X.tr_self i k.val _ _ hk

def levelDeckMap
    (hn : ∀ k ∈ X.K j, ∀ u ∈ X.K i, k * u * k⁻¹ ∈ X.K i) :
    X.LevelGroup (i := i) (j := j) → (X.Z i ⟶ X.Z i) :=
  Quotient.lift (fun k : X.K j => X.normalLevelMap hn k⁻¹) fun a b hab => by
    change QuotientGroup.leftRel ((X.K i).subgroupOf (X.K j)) a b at hab
    have hk : (b⁻¹ * a : X.K j).val ∈ X.K i := by
      have h : a⁻¹ * b ∈ (X.K i).subgroupOf (X.K j) := QuotientGroup.leftRel_apply.mp hab
      have h' : b⁻¹ * a ∈ (X.K i).subgroupOf (X.K j) := by
        simpa only [mul_inv_rev, inv_inv] using ((X.K i).subgroupOf (X.K j)).inv_mem h
      exact Subgroup.mem_subgroupOf.mp h'
    have he : b⁻¹ * a * a⁻¹ = b⁻¹ := by rw [mul_assoc, mul_inv_cancel, mul_one]
    rw [← he, ← X.normalLevelMap_mul, X.normalLevelMap_identity hn hk, Category.comp_id]

@[simp] private theorem levelDeckMap_mk
    (hn : ∀ k ∈ X.K j, ∀ u ∈ X.K i, k * u * k⁻¹ ∈ X.K i) (a : X.K j) :
    X.levelDeckMap hn (a : X.LevelGroup (i := i) (j := j)) = X.normalLevelMap hn a⁻¹ :=
  rfl

variable (hn : ∀ k ∈ X.K j, ∀ u ∈ X.K i, k * u * k⁻¹ ∈ X.K i)
variable [((X.K i).subgroupOf (X.K j)).Normal]

theorem levelDeckMap_one : X.levelDeckMap hn 1 = 𝟙 _ := by
  change X.normalLevelMap hn (1 : X.K j)⁻¹ = 𝟙 _
  exact X.normalLevelMap_identity hn (by simp)

theorem levelDeckMap_mul (a b : X.LevelGroup (i := i) (j := j)) :
    X.levelDeckMap hn (a * b) = X.levelDeckMap hn a ≫ X.levelDeckMap hn b := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  rw [← QuotientGroup.mk_mul, levelDeckMap_mk, levelDeckMap_mk, levelDeckMap_mk,
    X.normalLevelMap_mul, mul_inv_rev]

theorem levelDeckMap_comp_transition (hle : X.K i ≤ X.K j)
    (a : X.LevelGroup (i := i) (j := j)) :
    X.levelDeckMap hn a ≫ X.tr i j 1 (X.admitted_one hle).1 (X.admitted_one hle).2 =
      X.tr i j 1 (X.admitted_one hle).1 (X.admitted_one hle).2 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  rw [levelDeckMap_mk]
  let k := (a⁻¹ : X.K j)
  have hkj : X.admitted i j k.val :=
    ⟨X.K_le j _ k.2, fun u hu => hle (hn _ k.2 u hu)⟩
  let c := X.tr i j 1 (X.admitted_one hle).1 (X.admitted_one hle).2
  have h₁ : X.normalLevelMap hn k ≫ c = X.tr i j k.val hkj.1 hkj.2 := by
    unfold normalLevelMap c
    simpa only [one_mul] using X.tr_mul i i j k.val 1
      (X.K_le j _ k.2) (hn _ k.2) (X.admitted_one hle).1 (X.admitted_one hle).2
      (by simpa only [one_mul] using hkj.1) (by simpa only [one_mul] using hkj.2)
  have h₂ : c ≫ X.tr j j k.val (X.K_le j _ k.2) (fun u hu =>
      (X.K j).mul_mem ((X.K j).mul_mem k.2 hu) ((X.K j).inv_mem k.2)) =
        X.tr i j k.val hkj.1 hkj.2 := by
    unfold c
    simpa only [mul_one] using X.tr_mul i j j 1 k.val
      (X.admitted_one hle).1 (X.admitted_one hle).2 (X.K_le j _ k.2)
      (fun u hu => (X.K j).mul_mem ((X.K j).mul_mem k.2 hu) ((X.K j).inv_mem k.2))
      (by simpa only [mul_one] using hkj.1) (by simpa only [mul_one] using hkj.2)
  rw [X.tr_self j _ _ _ k.2, Category.comp_id] at h₂
  exact h₁.trans h₂.symm

theorem levelDeckMap_eq_one_of_fixed_point (hle : X.K i ≤ X.K j) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] (x : sp Ω ⟶ X.Z i) (a : X.LevelGroup (i := i) (j := j))
    (hx : x ≫ X.levelDeckMap hn a = x) : a = 1 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  rw [levelDeckMap_mk] at hx
  have hk : (a⁻¹ : X.K j).val ∈ X.K i :=
    X.free i j hle _ (a⁻¹).2 _ _ Ω x hx
  apply (QuotientGroup.eq_one_iff a).mpr
  have h : a⁻¹ ∈ (X.K i).subgroupOf (X.K j) := Subgroup.mem_subgroupOf.mpr hk
  simpa only [inv_inv] using ((X.K i).subgroupOf (X.K j)).inv_mem h

theorem existsUnique_levelDeckMap (hle : X.K i ≤ X.K j) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] (x y : sp Ω ⟶ X.Z i)
    (hxy : x ≫ X.tr i j 1 (X.admitted_one hle).1 (X.admitted_one hle).2 =
      y ≫ X.tr i j 1 (X.admitted_one hle).1 (X.admitted_one hle).2) :
    ∃! a : X.LevelGroup (i := i) (j := j), x ≫ X.levelDeckMap hn a = y := by
  obtain ⟨k, hk, _, _, hy⟩ := X.trans i j _ _ hn Ω x y hxy
  let a : X.LevelGroup (i := i) (j := j) := ((⟨k, hk⟩ : X.K j)⁻¹ : X.K j)
  have ha : x ≫ X.levelDeckMap hn a = y := by
    change x ≫ X.normalLevelMap hn (⟨k, hk⟩ : X.K j)⁻¹⁻¹ = y
    rw [inv_inv]
    exact hy.symm
  refine ⟨a, ha, fun b hb => ?_⟩
  have hfix : x ≫ X.levelDeckMap hn (b * a⁻¹) = x := by
    rw [X.levelDeckMap_mul, ← Category.assoc, hb, ← ha, Category.assoc,
      ← X.levelDeckMap_mul, mul_inv_cancel, X.levelDeckMap_one, Category.comp_id]
  exact mul_inv_eq_one.mp (X.levelDeckMap_eq_one_of_fixed_point hn hle x _ hfix)

end UpperTheory.Gal.G3.Tower

#print axioms UpperTheory.Gal.G3.Tower.existsUnique_levelDeckMap
