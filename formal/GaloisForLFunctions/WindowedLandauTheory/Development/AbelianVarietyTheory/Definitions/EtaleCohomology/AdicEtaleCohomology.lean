import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleTateResolutionReduction
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! The Tate coefficient reductions give an inverse system on cohomology.
Its limit carries a p-adic integer action by reduction on each component. -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace GlobalTheory.EtC

def redMap {Q q : ℕ} [NeZero Q] [NeZero q] (hq : q ∣ Q) (i : ℤ) :
    SemiMap (res (ZMod Q) (tw Q i)) (res (ZMod q) (tw q i)) :=
  (redMap_exists hq i).choose

theorem redMap_generator {Q q : ℕ} [NeZero Q] [NeZero q] (hq : q ∣ Q) (i : ℤ)
    (U : Scheme.{0}) (z : Prim Q Γ(U, ⊤)) :
    (redMap hq i).app U 0 (resGen i z) = resGen i (z.powDivisor hq) :=
  (redMap_exists hq i).choose_spec U z

def red {Q q : ℕ} [NeZero Q] [NeZero q] (hq : q ∣ Q) (E : Spc) (n i : ℤ) :
    Ht Q E n i →+ Ht q E n i :=
  (redMap hq i).op.app E n

theorem pull_red {Q q : ℕ} [NeZero Q] [NeZero q] (hq : q ∣ Q)
    {E E' : Spc} (f : E ⟶ E') (n i : ℤ) (x : Ht Q E' n i) :
    pull _ f _ n (red hq E' n i x) = red hq E n i (pull _ f _ n x) :=
  (redMap hq i).op.nat f n x

variable (l : ℕ) [Fact l.Prime]

def HtL (k : ℕ) (E : Spc) (n i : ℤ) : Type 1 := Ht (l ^ k) E n i

instance (k : ℕ) (E : Spc) (n i : ℤ) : AddCommGroup (HtL l k E n i) :=
  inferInstanceAs (AddCommGroup (Ht (l ^ k) E n i))

instance (k : ℕ) (E : Spc) (n i : ℤ) : Module ℤ_[l] (HtL l k E n i) :=
  Module.compHom (Ht (l ^ k) E n i) (PadicInt.toZModPow k)

theorem HtL.smul_eq (k k' : ℕ) (hk : k ≤ k') (E : Spc) (n i : ℤ) (r : ℤ_[l])
    (x : HtL l k E n i) :
    r • x = (PadicInt.toZModPow k' r).val • x := by
  have h : PadicInt.toZModPow k r = ((PadicInt.toZModPow k' r).val : ZMod (l ^ k)) := by
    rw [← PadicInt.zmod_cast_comp_toZModPow k k' hk, RingHom.comp_apply,
      ZMod.castHom_apply, ZMod.cast_eq_val]
  change PadicInt.toZModPow k r • (show Ht (l ^ k) E n i from x) = _
  rw [h, Nat.cast_smul_eq_nsmul]
  rfl

def redStep (k : ℕ) (E : Spc) (n i : ℤ) :
    HtL l (k + 1) E n i →+ HtL l k E n i := by
  haveI : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  exact red (pow_dvd_pow l (Nat.le_succ k)) E n i

theorem pull_redStep (k : ℕ) {E E' : Spc} (f : E ⟶ E') (n i : ℤ)
    (x : HtL l (k + 1) E' n i) :
    pull _ f _ n (redStep l k E' n i x) = redStep l k E n i (pull _ f _ n x) := by
  haveI : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  exact pull_red (pow_dvd_pow l (Nat.le_succ k)) f n i x

def HlSub (E : Spc) (n i : ℤ) : Submodule ℤ_[l] (∀ k, HtL l k E n i) where
  carrier := {x | ∀ k, redStep l k E n i (x (k + 1)) = x k}
  zero_mem' _ := map_zero _
  add_mem' {a b} ha hb k := (map_add (redStep l k E n i) (a (k + 1)) (b (k + 1))).trans
    (congrArg₂ (· + ·) (ha k) (hb k))
  smul_mem' r x hx k := by
    change redStep l k E n i (r • x (k + 1)) = r • x k
    rw [HtL.smul_eq l (k + 1) (k + 1) le_rfl, HtL.smul_eq l k (k + 1) (Nat.le_succ k), ← hx k]
    exact map_nsmul (redStep l k E n i) _ _

abbrev Hl (E : Spc) (n i : ℤ) : Type 1 := HlSub l E n i

def pullHl {E E' : Spc} (f : E ⟶ E') (n i : ℤ) : Hl l E' n i →ₗ[ℤ_[l]] Hl l E n i where
  toFun x := ⟨fun k => pull _ f _ n (x.val k),
    fun k => (pull_redStep l k f n i _).symm.trans (congrArg _ (x.2 k))⟩
  map_add' x y := Subtype.ext (funext fun k => map_add (pull _ f _ n) (x.val k) (y.val k))
  map_smul' r x := Subtype.ext (funext fun k =>
    (pullL (ZMod (l ^ k)) f (tw (l ^ k) i) n).map_smul (PadicInt.toZModPow k r) (x.val k))

theorem pullHl_id (E : Spc) (n i : ℤ) : pullHl l (𝟙 E) n i = LinearMap.id :=
  LinearMap.ext fun x => Subtype.ext (funext fun k => pull_id _ E _ n (x.val k))

theorem pullHl_comp {E E' E'' : Spc} (f : E ⟶ E') (g : E' ⟶ E'') (n i : ℤ) :
    pullHl l (f ≫ g) n i = (pullHl l f n i).comp (pullHl l g n i) :=
  LinearMap.ext fun x => Subtype.ext (funext fun k => pull_comp _ f g _ n (x.val k))

abbrev HQ (E : Spc) (n i : ℤ) : Type 1 := TensorProduct ℤ_[l] ℚ_[l] (Hl l E n i)

def pullHQ {E E' : Spc} (f : E ⟶ E') (n i : ℤ) : HQ l E' n i →ₗ[ℚ_[l]] HQ l E n i :=
  (pullHl l f n i).baseChange ℚ_[l]

theorem pullHQ_id (E : Spc) (n i : ℤ) : pullHQ l (𝟙 E) n i = LinearMap.id := by
  rw [pullHQ, pullHl_id, LinearMap.baseChange_id]

theorem pullHQ_comp {E E' E'' : Spc} (f : E ⟶ E') (g : E' ⟶ E'') (n i : ℤ) :
    pullHQ l (f ≫ g) n i = (pullHQ l f n i).comp (pullHQ l g n i) := by
  rw [pullHQ, pullHl_comp, LinearMap.baseChange_comp]
  rfl

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.redMap_generator
#print axioms GlobalTheory.EtC.pullHQ_comp
