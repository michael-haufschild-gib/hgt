import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.GroupBarChainLaws
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.GroupBarPrism
import Mathlib.GroupTheory.SemidirectProduct

/-! A right action and a multiplicative cocycle give transfer on the bar complexes. -/

noncomputable section

open UpperTheory.V.ZK

namespace UpperTheory.V.ZK.Trans

section Abstract

variable (A : Type) [CommRing A] {G H X Y M : Type} [Group G] [Group H] [CommGroup M]

def term (a : G → X → X) (c : G → X → M) (x : X) {m : ℕ} (g : Fin m → G) : Fin m → M :=
  fun i => c (g i) (a (Fin.partialProd g i.castSucc) x)

def tr [Fintype X] (a : G → X → X) (c : G → X → M) (m : ℕ) : Ch A G m →ₗ[A] Ch A M m :=
  Finsupp.linearCombination A fun g => ∑ x, Finsupp.single (term a c x g) 1

structure IsCoc (a : G → X → X) (c : G → X → M) : Prop where
  a_one : ∀ x, a 1 x = x
  a_mul : ∀ g h x, a (g * h) x = a h (a g x)
  c_mul : ∀ g h x, c (g * h) x = c g x * c h (a g x)

variable {A}

theorem tr_single [Fintype X] (a : G → X → X) (c : G → X → M) {m : ℕ} (g : Fin m → G) :
    tr A a c m (Finsupp.single g 1) = ∑ x, Finsupp.single (term a c x g) 1 := by
  simp [tr]

private theorem IsCoc.c_one {a : G → X → X} {c : G → X → M} (h : IsCoc a c) (x : X) : c 1 x = 1 := by
  have := h.c_mul 1 1 x
  rw [one_mul, h.a_one] at this
  exact (mul_eq_left.1 this.symm)

private theorem IsCoc.term_eq {a : G → X → X} {c : G → X → M} (h : IsCoc a c) (x : X) {m : ℕ} (g : Fin m → G)
    (i : Fin m) : term a c x g i = (c (Fin.partialProd g i.castSucc) x)⁻¹ * c (Fin.partialProd g i.succ) x := by
  rw [Fin.partialProd_succ, h.c_mul, inv_mul_cancel_left]; rfl

private theorem IsCoc.pp {a : G → X → X} {c : G → X → M} (h : IsCoc a c) (x : X) {m : ℕ} (g : Fin m → G)
    (i : Fin (m + 1)) : Fin.partialProd (term a c x g) i = c (Fin.partialProd g i) x := by
  induction i using Fin.induction with
  | zero => simp [h.c_one]
  | succ i ih => rw [Fin.partialProd_succ, ih, h.term_eq, mul_inv_cancel_left]

private theorem IsCoc.contract {a : G → X → X} {c : G → X → M} (h : IsCoc a c) (x : X) {m : ℕ}
    (g : Fin (m + 1) → G) (j : Fin (m + 1)) :
    term a c x (Fin.contractNth j (· * ·) g) = Fin.contractNth j (· * ·) (term a c x g) := by
  funext i
  rw [← Fin.inv_partialProd_mul_eq_contractNth, h.pp, h.pp, h.term_eq, Fin.partialProd_contractNth]
  simp only [Function.comp_apply, Fin.succ_succAbove_succ]

private theorem IsCoc.tail {a : G → X → X} {c : G → X → M} (h : IsCoc a c) (x : X) {m : ℕ}
    (g : Fin (m + 1) → G) :
    (fun i : Fin m => term a c x g i.succ) = term a c (a (g 0) x) (fun i => g i.succ) := by
  funext i
  simp only [term]
  rw [← Fin.succ_castSucc, Fin.partialProd_succ', h.a_mul]
  rfl

private def IsCoc.perm {a : G → X → X} {c : G → X → M} (h : IsCoc a c) (g : G) : X ≃ X where
  toFun := a g
  invFun := a g⁻¹
  left_inv x := by rw [← h.a_mul, mul_inv_cancel, h.a_one]
  right_inv x := by rw [← h.a_mul, inv_mul_cancel, h.a_one]

theorem bd_single {m : ℕ} (g : Fin (m + 1) → G) : bd A G m (Finsupp.single g 1) =
    Finsupp.single (fun i => g i.succ) 1 +
      ∑ j : Fin (m + 1), ((-1 : A) ^ ((j : ℕ) + 1)) • Finsupp.single (Fin.contractNth j (· * ·) g) 1 := by
  simp only [bd, Finsupp.linearCombination_single, one_smul]

theorem cm_single (f : G →* H) {m : ℕ} (g : Fin m → G) :
    cm A f m (Finsupp.single g 1) = Finsupp.single (fun i => f (g i)) 1 := by
  simp [cm]

theorem ext1 {B : Type} [AddCommGroup B] [Module A B] {m : ℕ} {f f' : Ch A G m →ₗ[A] B}
    (h : ∀ g, f (Finsupp.single g 1) = f' (Finsupp.single g 1)) : f = f' :=
  Finsupp.lhom_ext' fun g => LinearMap.ext_ring (h g)

theorem IsCoc.tr_bd [Fintype X] {a : G → X → X} {c : G → X → M} (h : IsCoc a c) (m : ℕ)
    (z : Ch A G (m + 1)) : bd A M m (tr A a c (m + 1) z) = tr A a c m (bd A G m z) := by
  refine LinearMap.congr_fun (ext1 (f := (bd A M m).comp (tr A a c (m + 1)))
    (f' := (tr A a c m).comp (bd A G m)) fun g => ?_) z
  simp only [LinearMap.comp_apply, tr_single, bd_single, map_sum, map_add, map_smul, Finset.sum_add_distrib,
    Finset.smul_sum, h.contract, h.tail]
  congr 1
  · exact Equiv.sum_comp (h.perm (g 0)) fun x => Finsupp.single (term a c x fun i => g i.succ) (1 : A)
  · exact Finset.sum_comm

theorem IsCoc.tr_Bd [Fintype X] {a : G → X → X} {c : G → X → M} (h : IsCoc a c) {m : ℕ}
    {z : Ch A G m} (hz : Bd z) : Bd (tr A a c m z) := by
  obtain ⟨y, rfl⟩ := hz
  exact ⟨_, h.tr_bd m y⟩

private theorem pp_map (f : G →* H) {m : ℕ} (g : Fin m → G) (j : Fin (m + 1)) :
    Fin.partialProd (fun i => f (g i)) j = f (Fin.partialProd g j) := by
  induction j using Fin.induction with
  | zero => simp
  | succ i ih => rw [Fin.partialProd_succ, Fin.partialProd_succ, ih, map_mul]

theorem tr_pull [Fintype X] [Fintype Y] (f : G →* H) (p : X → Y) {a : G → X → X} {c : G → X → M}
    {a' : H → Y → Y} {c' : H → Y → M} (ha : ∀ g x, p (a g x) = a' (f g) (p x))
    (hc : ∀ g x, c g x = c' (f g) (p x)) (hp : ∀ y, (Nat.card {x // p x = y} : A) = 1) (m : ℕ) (z : Ch A G m) :
    tr A a c m z = tr A a' c' m (cm A f m z) := by
  classical
  refine LinearMap.congr_fun (ext1 (f := tr A a c m) (f' := (tr A a' c' m).comp (cm A f m)) fun g => ?_) z
  simp only [LinearMap.comp_apply, tr_single, cm_single]
  have h1 : ∀ x, term a c x g = term a' c' (p x) fun i => f (g i) := fun x => by
    funext i
    simp only [term, pp_map, hc, ha]
  simp only [h1]
  rw [← Finset.sum_fiberwise Finset.univ p]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => Finsupp.single (term a' c' y fun i => f (g i)) (1 : A))
    fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const, ← Nat.cast_smul_eq_nsmul A,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hp, one_smul]

theorem tr_sum [Fintype X] [Fintype Y] (a : G → X → X) (c : G → X → M) (a' : G → Y → Y) (c' : G → Y → M)
    (m : ℕ) (z : Ch A G m) :
    tr A (fun g => Sum.map (a g) (a' g)) (fun g => Sum.elim (c g) (c' g)) m z = tr A a c m z + tr A a' c' m z := by
  refine LinearMap.congr_fun (ext1 (f := tr A (fun g => Sum.map (a g) (a' g)) (fun g => Sum.elim (c g) (c' g)) m)
    (f' := tr A a c m + tr A a' c' m) fun g => ?_) z
  simp only [LinearMap.add_apply, tr_single, Fintype.sum_sum_type]
  rfl

theorem card_id (y : X) : (Nat.card {x // id x = y} : A) = 1 := by simp

theorem tr_cob [Fintype X] {a : G → X → X} {c c' : G → X → M} (h : IsCoc a c) (h' : IsCoc a c') (b : X → M)
    (hb : ∀ g x, c' g x = (b x)⁻¹ * c g x * b (a g x)) {m : ℕ} {z : Ch A G (m + 1)} (hz : Cyc z) :
    Bd (tr A a c' (m + 1) z - tr A a c (m + 1) z) := by
  letI : MulAction G X :=
    { smul := fun g x => a g⁻¹ x
      one_smul := fun x => show a 1⁻¹ x = x by rw [inv_one, h.a_one]
      mul_smul := fun g g' x => show a (g * g')⁻¹ x = a g⁻¹ (a g'⁻¹ x) by rw [mul_inv_rev, h.a_mul] }
  have hs : ∀ (g : G) (n : X → M) (x : X), (mulAutArrow g n) x = n (a g x) := fun g n x =>
    show n (a g⁻¹⁻¹ x) = _ by rw [inv_inv]
  let W := (X → M) ⋊[mulAutArrow] G
  let aW : W → X → X := fun w => a w.right
  let cW : W → X → M := fun w => w.left
  have hW : IsCoc aW cW := ⟨h.a_one, fun g g' x => h.a_mul _ _ x, fun g g' x => by
    simp only [cW, aW, W, SemidirectProduct.mul_left, Pi.mul_apply, hs]⟩
  let ρ : ∀ {d : G → X → M}, IsCoc a d → (G →* W) := fun {d} hd => MonoidHom.mk' (fun g => ⟨d g, g⟩) fun g g' => by
    refine SemidirectProduct.ext (funext fun x => ?_) rfl
    simp only [W, SemidirectProduct.mul_left, Pi.mul_apply, hs, hd.c_mul]
  have e : ∀ {d : G → X → M} (hd : IsCoc a d), tr A a d (m + 1) z = tr A aW cW (m + 1) (cm A (ρ hd) (m + 1) z) :=
    fun {d} hd => tr_pull (ρ hd) id (a := a) (c := d) (a' := aW) (c' := cW) (fun _ _ => rfl) (fun _ _ => rfl) card_id _ _
  let β : W := SemidirectProduct.inl b
  have e2 : ρ h' = (MulAut.conj β⁻¹).toMonoidHom.comp (ρ h) := by
    ext g : 1
    show (⟨c' g, g⟩ : W) = β⁻¹ * ⟨c g, g⟩ * β⁻¹⁻¹
    refine SemidirectProduct.ext (funext fun x => ?_) (by simp [β, W])
    simp [β, W, hs, hb, h.a_one]
  obtain ⟨-, s2, s3, -, -⟩ := sChain A
  rw [e h, e h', ← map_sub, e2, s3]
  refine hW.tr_Bd ⟨prism A β (m + 1) (cm A (ρ h) (m + 1) z), ?_⟩
  rw [← sPrism A W β m, s2, show bd A G m z = 0 from hz, map_zero, map_zero, add_zero]

end Abstract

end UpperTheory.V.ZK.Trans

end

#print axioms UpperTheory.V.ZK.Trans.IsCoc.tr_bd
#print axioms UpperTheory.V.ZK.Trans.tr_cob
