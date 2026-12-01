import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.MultiplicativeTateNorm
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.CompleteGroupFiltration

/-! A stable descending filtration carries norm and augmentation maps on its successive quotients. -/

namespace GroundTheory.LocalField

open Finset Filter

section Filtration

structure StableFiltration (G V : Type*) [Group G] [CommGroup V] [MulDistribMulAction G V] where

  F : ℕ → Subgroup V

  antitone : Antitone F

  smul_mem : ∀ (n : ℕ) (g : G) {x : V}, x ∈ F n → g • x ∈ F n

namespace StableFiltration

variable {G V : Type*} [Group G] [CommGroup V] [MulDistribMulAction G V]
  (S : StableFiltration G V)

instance instMulDistribMulActionF (n : ℕ) : MulDistribMulAction G (S.F n) where
  smul g x := ⟨g • (x : V), S.smul_mem n g x.2⟩
  one_smul x := Subtype.ext (one_smul G (x : V))
  mul_smul g h x := Subtype.ext (mul_smul g h (x : V))
  smul_mul g x y := Subtype.ext (smul_mul' g (x : V) y)
  smul_one g := Subtype.ext (smul_one g)

@[simp]
theorem coe_smul_F {n : ℕ} (g : G) (x : S.F n) : ((g • x : S.F n) : V) = g • (x : V) := rfl

def gr (n : ℕ) : Type _ := S.F n ⧸ (S.F (n + 1)).subgroupOf (S.F n)

instance instCommGroupGr (n : ℕ) : CommGroup (S.gr n) :=
  QuotientGroup.Quotient.commGroup _

def grMk (n : ℕ) : S.F n →* S.gr n := QuotientGroup.mk' _

theorem grMk_surjective (n : ℕ) : Function.Surjective (S.grMk n) :=
  QuotientGroup.mk'_surjective _

theorem grMk_eq_one_iff {n : ℕ} (x : S.F n) : S.grMk n x = 1 ↔ (x : V) ∈ S.F (n + 1) :=
  (QuotientGroup.eq_one_iff x).trans Subgroup.mem_subgroupOf

theorem grMk_eq_grMk_iff {n : ℕ} (x y : S.F n) :
    S.grMk n x = S.grMk n y ↔ (x : V) / y ∈ S.F (n + 1) := by
  rw [← div_eq_one, ← map_div, grMk_eq_one_iff]
  rfl

def grAct (n : ℕ) (g : G) : S.gr n →* S.gr n :=
  QuotientGroup.map _ _ (MulDistribMulAction.toMonoidHom (S.F n) g) fun x hx => by
    rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf] at *
    exact S.smul_mem (n + 1) g hx

theorem grAct_grMk {n : ℕ} (g : G) (x : S.F n) : S.grAct n g (S.grMk n x) = S.grMk n (g • x) :=
  rfl

instance instMulDistribMulActionGr (n : ℕ) : MulDistribMulAction G (S.gr n) where
  smul g q := S.grAct n g q
  one_smul q := by
    obtain ⟨x, rfl⟩ := S.grMk_surjective n q
    exact (S.grAct_grMk 1 x).trans (congrArg _ (one_smul G x))
  mul_smul g h q := by
    obtain ⟨x, rfl⟩ := S.grMk_surjective n q
    change S.grAct n (g * h) (S.grMk n x) = S.grAct n g (S.grAct n h (S.grMk n x))
    rw [grAct_grMk, grAct_grMk, grAct_grMk, mul_smul]
  smul_mul g q r := map_mul (S.grAct n g) q r
  smul_one g := map_one (S.grAct n g)

theorem smul_grMk {n : ℕ} (g : G) (x : S.F n) : g • S.grMk n x = S.grMk n (g • x) := rfl

variable [Fintype G]

theorem coe_tateNorm_F {n : ℕ} (x : S.F n) : ((tateNorm G (S.F n) x : S.F n) : V) = tateNorm G V x := by
  rw [tateNorm_apply, tateNorm_apply, SubmonoidClass.coe_finsetProd]
  rfl

theorem coe_augMap_F {n : ℕ} (m : G → S.F n) :
    ((augMap G (S.F n) m : S.F n) : V) = augMap G V (fun g => (m g : V)) := by
  rw [augMap_apply, augMap_apply, SubmonoidClass.coe_finsetProd]
  rfl

theorem tateNorm_grMk {n : ℕ} (x : S.F n) :
    tateNorm G (S.gr n) (S.grMk n x) = S.grMk n (tateNorm G (S.F n) x) := by
  rw [tateNorm_apply, tateNorm_apply, map_prod]
  rfl

theorem augMap_grMk {n : ℕ} (m : G → S.F n) :
    augMap G (S.gr n) (fun g => S.grMk n (m g)) = S.grMk n (augMap G (S.F n) m) := by
  rw [augMap_apply, augMap_apply, map_prod]
  simp only [map_div, smul_grMk]

theorem tateNorm_mem {n : ℕ} {x : V} (hx : x ∈ S.F n) : tateNorm G V x ∈ S.F n :=
  Subgroup.prod_mem _ fun g _ => S.smul_mem n g hx

theorem augMap_mem {n : ℕ} {m : G → V} (hm : ∀ g, m g ∈ S.F n) : augMap G V m ∈ S.F n :=
  Subgroup.prod_mem _ fun g _ => Subgroup.div_mem _ (S.smul_mem n g (hm g)) (hm g)

theorem subsingleton_tateZero_gr_iff (n : ℕ) :
    Subsingleton (TateZero G (S.gr n)) ↔
      ∀ x ∈ S.F n, (∀ g : G, g • x / x ∈ S.F (n + 1)) →
        ∃ y ∈ S.F n, x / tateNorm G V y ∈ S.F (n + 1) := by
  rw [subsingleton_tateZero_iff]
  constructor
  · intro h x hx hinv
    obtain ⟨q, hq⟩ := h (S.grMk n ⟨x, hx⟩) fun g => by
      rw [smul_grMk, grMk_eq_grMk_iff]
      exact hinv g
    obtain ⟨y, rfl⟩ := S.grMk_surjective n q
    rw [tateNorm_grMk, eq_comm, grMk_eq_grMk_iff, coe_tateNorm_F] at hq
    exact ⟨y, y.2, hq⟩
  · intro h q hq
    obtain ⟨x, rfl⟩ := S.grMk_surjective n q
    obtain ⟨y, hy, hxy⟩ := h x x.2 fun g => by
      have := hq g
      rw [smul_grMk, grMk_eq_grMk_iff] at this
      exact this
    refine ⟨S.grMk n ⟨y, hy⟩, ?_⟩
    rw [tateNorm_grMk, eq_comm, grMk_eq_grMk_iff, coe_tateNorm_F]
    exact hxy

theorem subsingleton_tateNegOne_gr_iff (n : ℕ) :
    Subsingleton (TateNegOne G (S.gr n)) ↔
      ∀ x ∈ S.F n, tateNorm G V x ∈ S.F (n + 1) →
        ∃ m : G → V, (∀ g, m g ∈ S.F n) ∧ x / augMap G V m ∈ S.F (n + 1) := by
  rw [subsingleton_tateNegOne_iff, augmentation_eq_range]
  constructor
  · intro h x hx hN
    obtain ⟨q, hq⟩ := h (S.grMk n ⟨x, hx⟩) (by
      rw [tateNorm_grMk, grMk_eq_one_iff, coe_tateNorm_F]
      exact hN)
    have hl : ∀ g, ∃ y, S.grMk n y = q g := fun g => S.grMk_surjective n (q g)
    choose m hm using hl
    have e : q = fun g => S.grMk n (m g) := funext fun g => (hm g).symm
    rw [e, augMap_grMk, eq_comm, grMk_eq_grMk_iff, coe_augMap_F] at hq
    exact ⟨fun g => (m g : V), fun g => (m g).2, hq⟩
  · intro h q hq
    obtain ⟨x, rfl⟩ := S.grMk_surjective n q
    rw [tateNorm_grMk, grMk_eq_one_iff, coe_tateNorm_F] at hq
    obtain ⟨m, hm, hxm⟩ := h x x.2 hq
    refine ⟨fun g => S.grMk n ⟨m g, hm g⟩, ?_⟩
    rw [augMap_grMk, eq_comm, grMk_eq_grMk_iff, coe_augMap_F]
    exact hxm

end StableFiltration

end Filtration

end GroundTheory.LocalField

#print axioms GroundTheory.LocalField.StableFiltration.subsingleton_tateNegOne_gr_iff
