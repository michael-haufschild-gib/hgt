import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ContinuationRank

/-!
# Joint laws as invariant spaces of scalar responses

Fix a vector space V of compatible data, any collection of bilinear products,
linear operations, and required elements. A law is a subspace closed under
these operations and containing the required elements. A restriction forgets
a subspace Lᵢ stable under all operations with arbitrary other inputs. A law
gives all the prescribed restrictions when A + Lᵢ = V for each i.

Scalar responses are linear forms with a component for every word of unary
operations and multiplication on either side. They obey a Leibniz rule at
every continuation. These are linear equations fixed before choosing a law.

The common kernel of the responses annihilating A after every continuation is
the least law containing A and all products of two omitted changes whenever
A + Lᵢ = V for some i. Three pairwise independent corrections make recovery
exact for every law with the prescribed restrictions. The products need not
be associative, commutative, unital or compatible with the unary operations.
-/

namespace HTGeometry.ConstraintRelativity.JointLaw

open Module Continuation
noncomputable section

variable {k V ι α β : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The available operations and changes invisible on each restriction. -/
structure System (k V ι α β : Type*) [Field k] [AddCommGroup V] [Module k V] where
  required : Set V
  op : α → End k V
  prod : β → V →ₗ[k] V →ₗ[k] V
  omitted : ι → Submodule k V

/-- The letters act before the remaining operations in a word. -/
inductive Letter (V α β : Type*)
  | unary (a : α)
  | left (b : β) (x : V)
  | right (b : β) (y : V)

abbrev History (k V α β : Type*) [Field k] [AddCommGroup V] [Module k V] :=
  List (Letter V α β) → Dual k V

variable (S : System k V ι α β)

/-- Actions on the data, before imposing any particular law. -/
def operate : Letter V α β → End k V
  | .unary a => S.op a
  | .left b x => S.prod b x
  | .right b y => (S.prod b).flip y

/-- The operations are well defined on each restricted experiment. -/
def Local : Prop := ∀ i, Stable (operate S) (S.omitted i)

/-- Distinct omitted changes have zero product in either order. -/
def Separate : Prop :=
  ∀ i j, i ≠ j → ∀ b, ∀ x ∈ S.omitted i, ∀ y ∈ S.omitted j, S.prod b x y = 0

/-- A possible joint law. -/
structure Law (A : Submodule k V) : Prop where
  marked : ∀ x ∈ S.required, x ∈ A
  unary : Stable S.op A
  binary : ∀ b, ∀ x ∈ A, ∀ y ∈ A, S.prod b x y ∈ A

def Covers (A : Submodule k V) (i : ι) : Prop :=
  ∀ x, ∃ u ∈ S.omitted i, x - u ∈ A

def Full (A : Submodule k V) : Prop := ∀ i, Covers S A i

/-- Every second-order change already lies in the law. -/
def Squares (A : Submodule k V) : Prop :=
  ∀ i j b, ∀ x ∈ S.omitted i, ∀ y ∈ S.omitted j, S.prod b x y ∈ A

/-- A response that obeys the linear equations of all the operations.
Multiplying by a change at any omitted site acts by zero on the discrepancy. -/
structure Equations (h : History k V α β) : Prop where
  marked : ∀ w, ∀ x ∈ S.required, h w x = 0
  unary : ∀ w a x, h (.unary a :: w) x = h w (S.op a x)
  leibniz : ∀ w b x y, h w (S.prod b x y) =
    h (.left b x :: w) y + h (.right b y :: w) x
  left : ∀ w b i, ∀ z ∈ S.omitted i, ∀ y, h (.left b z :: w) y = 0
  right : ∀ w b i, ∀ z ∈ S.omitted i, ∀ x, h (.right b z :: w) x = 0

/-- The full space of possible scalar experiments. -/
def experiments : Submodule k (History k V α β) where
  carrier := {h | Equations S h}
  zero_mem' := by constructor <;> intros <;> simp
  add_mem' := by
    intro f g hf hg
    change Equations S f at hf
    change Equations S g at hg
    constructor
    · intro w x hx
      simp [hf.marked w x hx, hg.marked w x hx]
    · intro w a x
      simp [hf.unary, hg.unary]
    · intro w b x y
      simp only [Pi.add_apply, LinearMap.add_apply, hf.leibniz, hg.leibniz]
      exact add_add_add_comm _ _ _ _
    · intro w b i z hz y
      simp [hf.left w b i z hz, hg.left w b i z hz]
    · intro w b i z hz x
      simp [hf.right w b i z hz, hg.right w b i z hz]
  smul_mem' := by
    intro c f hf
    change Equations S f at hf
    constructor
    · intro w x hx
      simp [hf.marked w x hx]
    · intro w a x
      simp [hf.unary]
    · intro w b x y
      simp [hf.leibniz, mul_add]
    · intro w b i z hz y
      simp [hf.left w b i z hz]
    · intro w b i z hz x
      simp [hf.right w b i z hz]

/-- Experiments which annihilate the prescribed data after every continuation. -/
def tests (A : Submodule k V) : Submodule k (History k V α β) where
  carrier := {h | Equations S h ∧ ∀ w, ∀ x ∈ A, h w x = 0}
  zero_mem' := ⟨(experiments S).zero_mem, fun _ _ _ => rfl⟩
  add_mem' := fun {f g} hf hg => ⟨(experiments S).add_mem hf.1 hg.1, by
    intro w x hx
    simp [hf.2 w x hx, hg.2 w x hx]⟩
  smul_mem' := fun c f hf => ⟨(experiments S).smul_mem c hf.1, by
    intro w x hx
    simp [hf.2 w x hx]⟩

/-- Keep the values after appending the specified continuation. -/
def after (w : List (Letter V α β)) : End k (History k V α β) where
  toFun h u := h (u ++ w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def read : History k V α β →ₗ[k] Dual k V where
  toFun h := h []
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The data that cannot be distinguished from zero. -/
def joint (H : Submodule k (History k V α β)) : Submodule k V :=
  (H.map read).dualCoannihilator

variable {S} {A B : Submodule k V} {H P : Submodule k (History k V α β)}

theorem mem_joint {x : V} : x ∈ joint H ↔ ∀ h ∈ H, h [] x = 0 := by
  rw [joint, Submodule.mem_dualCoannihilator]
  constructor
  · exact fun hx h hh => hx _ (Submodule.mem_map.mpr ⟨h,hh,rfl⟩)
  · rintro hx f ⟨h,hh,rfl⟩
    exact hx _ hh

theorem tests_anti (S : System k V ι α β) (e : A ≤ B) : tests S B ≤ tests S A :=
  fun _ h => ⟨h.1,fun w x hx => h.2 w x (e hx)⟩

theorem joint_anti (e : H ≤ P) : joint P ≤ joint H :=
  fun _ hx => mem_joint.mpr fun h hh => mem_joint.mp hx h (e hh)

theorem tests_le (S : System k V ι α β) (A : Submodule k V) :
    tests S A ≤ experiments S := fun _ h => h.1

theorem tests_stable (S : System k V ι α β) (A : Submodule k V) :
    Stable after (tests S A) := by
  intro w f hf
  have he : Equations S f := hf.1
  exact ⟨⟨fun u => he.marked (u ++ w), fun u => he.unary (u ++ w),
    fun u => he.leibniz (u ++ w), fun u => he.left (u ++ w),
    fun u => he.right (u ++ w)⟩, fun u => hf.2 (u ++ w)⟩

/-- The order reversal between data and all tests that they pass. -/
theorem tests_iff (he : H ≤ experiments S) (hs : Stable after H) :
    H ≤ tests S A ↔ A ≤ joint H := by
  constructor
  · exact fun h x hx => mem_joint.mpr fun f hf => (h hf).2 [] x hx
  · intro e f hf
    exact ⟨he hf,fun w x hx => mem_joint.mp (e hx) _ (hs w _ hf)⟩

theorem joint_law (he : H ≤ experiments S) (hs : Stable after H) : Law S (joint H) := by
  constructor
  · intro x hx
    exact mem_joint.mpr fun f hf => (show Equations S f from he hf).marked [] x hx
  · intro a x hx
    apply mem_joint.mpr
    intro f hf
    rw [← (show Equations S f from he hf).unary]
    exact mem_joint.mp hx _ (hs [.unary a] _ hf)
  · intro b x hx y hy
    apply mem_joint.mpr
    intro f hf
    rw [(show Equations S f from he hf).leibniz,
      show f [.left b x] y = 0 from mem_joint.mp hy _ (hs [.left b x] _ hf),
      show f [.right b y] x = 0 from mem_joint.mp hx _ (hs [.right b y] _ hf), add_zero]

theorem joint_squares (he : H ≤ experiments S) : Squares S (joint H) := by
  intro i j b x hx y hy
  apply mem_joint.mpr
  intro f hf
  have e : Equations S f := he hf
  rw [e.leibniz, e.left _ _ i _ hx, e.right _ _ j _ hy, add_zero]

/-- On each omitted site the response after a word is ordinary evaluation
of its initial functional on the continued input. -/
theorem Equations.on_site {h : History k V α β} (e : Equations S h)
    (w : List (Letter V α β)) (a : Letter V α β) (i : ι) (z : V) (hz : z ∈ S.omitted i) :
    h (a :: w) z = h w (operate S a z) := by
  cases a with
  | unary u => exact e.unary w u z
  | left b x =>
    rw [operate, e.leibniz, e.right w b i z hz, add_zero]
  | right b y =>
    rw [operate, LinearMap.flip_apply, e.leibniz, e.left w b i z hz, zero_add]

theorem Equations.word {h : History k V α β} (e : Equations S h) (hl : Local S)
    (w : List (Letter V α β)) (i : ι) (z : V) (hz : z ∈ S.omitted i) :
    h w z = h [] (act (operate S) w z) := by
  induction w generalizing z with
  | nil => rfl
  | cons a w ih => exact (e.on_site w a i z hz).trans (ih _ (hl i a _ hz))

/-- An experiment annihilating A is determined by its value on any one
site on which corrections suffice. -/
theorem tests_faithful (hl : Local S) {i : ι} (ha : Covers S A i)
    (f : History k V α β) (hf : f ∈ tests S A)
    (h0 : ∀ z ∈ S.omitted i, f [] z = 0) : f = 0 := by
  funext w
  apply LinearMap.ext
  intro x
  obtain ⟨z,hz,he⟩ := ha x
  have h := hf.2 w _ he
  have e : Equations S f := hf.1
  have cert : ∀ w, ∀ z ∈ S.omitted i, act (operate S) w z ∈ S.omitted i := by
    intro u
    induction u with
    | nil => exact fun _ hu => hu
    | cons a u ih => exact fun _ hu => ih _ (hl i a _ hu)
  rw [map_sub, sub_eq_zero, e.word hl w i z hz, h0 _ (cert w z hz)] at h
  exact h

/-- Correct each multiplier into A. The corrections need not be linear
functions of the multipliers. Each fixed letter still acts linearly. -/
def corrected (S : System k V ι α β) (r : V → V) : Letter V α β → End k V
  | .unary a => S.op a
  | .left b x => S.prod b (x - r x)
  | .right b y => (S.prod b).flip (y - r y)

private theorem corrected_stable (ha : Law S A) {r : V → V} (hr : ∀ x, x - r x ∈ A) :
    Stable (corrected S r) A := by
  intro a x hx
  cases a with
  | unary u => exact ha.unary u x hx
  | left b y => exact ha.binary b _ (hr y) _ hx
  | right b y => exact ha.binary b _ hx _ (hr y)

/-- Every initial linear test has a continuation satisfying all equations.
Only the products of two changes need to vanish in the quotient. -/
theorem extend (ha : Law S A) (hp : Squares S A) {i : ι} (hc : Covers S A i)
    (f : Dual k V) (hf : f ∈ A.dualAnnihilator) :
    ∃ h ∈ tests S A, h [] = f := by
  choose r hr hm using hc
  let G := corrected S r
  let h : History k V α β := fun w => f.comp (act G w)
  have stable := corrected_stable ha hm
  have vanish : ∀ w, ∀ x ∈ A, h w x = 0 := by
    intro w
    induction w with
    | nil => exact (Submodule.mem_dualAnnihilator _).mp hf
    | cons a w ih => exact fun x hx => ih _ (stable a _ hx)
  refine ⟨h, ⟨?_,vanish⟩, rfl⟩
  constructor
  · exact fun w x hx => vanish w _ (ha.marked x hx)
  · intros; rfl
  · intro w b x y
    have hk := vanish w _ (ha.binary b _ (hm x) _ (hm y))
    have hz := vanish w _ (hp i i b _ (hr x) _ (hr y))
    change h w (S.prod b x y) =
      h w (S.prod b (x - r x) y) + h w (S.prod b x (y - r y))
    have e : S.prod b (x - r x) y + S.prod b x (y - r y) =
        S.prod b x y + S.prod b (x - r x) (y - r y) - S.prod b (r x) (r y) := by
      simp only [map_sub, LinearMap.sub_apply]
      abel
    rw [← map_add, e, map_sub, map_add, hk, hz, sub_zero, add_zero]
  · intro w b j z hz y
    change h w (S.prod b (z - r z) y) = 0
    have e := vanish w _ (ha.binary b _ (hm z) _ (hm y))
    have h₁ := vanish w _ (hp j i b _ hz _ (hr y))
    have h₂ := vanish w _ (hp i i b _ (hr z) _ (hr y))
    simpa only [map_sub, LinearMap.sub_apply, h₁, h₂, sub_zero] using e
  · intro w b j z hz x
    change h w (S.prod b x (z - r z)) = 0
    have e := vanish w _ (ha.binary b _ (hm x) _ (hm z))
    have h₁ := vanish w _ (hp i j b _ (hr x) _ hz)
    have h₂ := vanish w _ (hp i i b _ (hr x) _ (hr z))
    rw [map_sub (S.prod b), LinearMap.sub_apply, map_sub (h w),
      map_sub (S.prod b (r x)), map_sub (h w), h₁, h₂, sub_zero, sub_zero] at e
    exact e

theorem tests_read (ha : Law S A) (hp : Squares S A) {i : ι} (hc : Covers S A i) :
    (tests S A).map read = A.dualAnnihilator := by
  apply le_antisymm
  · rintro _ ⟨f,hf,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (hf.2 [])
  · intro f hf
    obtain ⟨g,hg,he⟩ := extend ha hp hc f hf
    exact Submodule.mem_map.mpr ⟨g,hg,he⟩

theorem recover (ha : Law S A) (hp : Squares S A) {i : ι} (hc : Covers S A i) :
    joint (tests S A) = A := by
  rw [joint, tests_read ha hp hc, Subspace.dualAnnihilator_dualCoannihilator_eq]

theorem le_joint_tests (S : System k V ι α β) (A : Submodule k V) :
    A ≤ joint (tests S A) := (tests_iff (tests_le S A) (tests_stable S A)).mp le_rfl

/-- For overlapping restrictions the equations impose exactly the closure
under the operations, the required elements, and the quadratic changes. -/
theorem least {i : ι} (hc : Covers S A i) :
    IsLeast {B : Submodule k V | A ≤ B ∧ Law S B ∧ Squares S B} (joint (tests S A)) := by
  refine ⟨⟨le_joint_tests S A, joint_law (tests_le S A) (tests_stable S A),
    joint_squares (tests_le S A)⟩, ?_⟩
  rintro B ⟨he,ha,hp⟩
  have hb : Covers S B i := fun x => by
    obtain ⟨u,hu,hx⟩ := hc x
    exact ⟨u,hu,he hx⟩
  exact (joint_anti (tests_anti S he)).trans_eq (recover ha hp hb)

theorem exact_iff {i : ι} (hc : Covers S A i) :
    joint (tests S A) = A ↔ Law S A ∧ Squares S A := by
  constructor
  · intro e
    have h := (least hc).1
    rw [e] at h
    exact h.2
  · exact fun h => recover h.1 h.2 hc

/-- Three disjoint corrections force the missing quadratic terms. -/
theorem Separate.squares (hd : Separate S) (ha : Law S A) (hf : Full S A)
    {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : Squares S A := by
  have sq (a u v : ι) (hau : a ≠ u) (hav : a ≠ v) (huv : u ≠ v)
      (b : β) (x : V) (hx : x ∈ S.omitted a) (y : V) (hy : y ∈ S.omitted a) :
      S.prod b x y ∈ A := by
    obtain ⟨p,hp,he⟩ := hf u x
    obtain ⟨q,hq,hg⟩ := hf v y
    have e := ha.binary b _ he _ hg
    rw [map_sub (S.prod b), LinearMap.sub_apply, map_sub, map_sub, hd a v hav b _ hx _ hq,
      hd u a hau.symm b _ hp _ hy, hd u v huv b _ hp _ hq, sub_zero, sub_zero, sub_zero] at e
    exact e
  intro a c b x hx y hy
  by_cases h : a = c
  · subst c
    by_cases hu : a = i
    · subst a
      exact sq i j l hij hil hjl b x hx y hy
    by_cases hv : a = j
    · subst a
      exact sq j i l hu hjl hil b x hx y hy
    exact sq a i j hu hv hij b x hx y hy
  · rw [hd a c h b x hx y hy]
    exact A.zero_mem

theorem Separate.reconstruction (hd : Separate S) (ha : Law S A) (hf : Full S A)
    {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    joint (tests S A) = A :=
  recover ha (hd.squares ha hf hij hil hjl) (hf i)

/-- Each omitted space must distinguish the entire experiment, including
all its continuations, by restriction of the initial value alone. -/
def Faithful (S : System k V ι α β) (H : Submodule k (History k V α β)) : Prop :=
  ∀ i, ∀ f ∈ H, (∀ z ∈ S.omitted i, f [] z = 0) → f = 0

/-- Double annihilation is algebraic closure in the weak dual pairing.
This last condition is automatic for finite-dimensional spaces of tests. -/
structure Admissible (S : System k V ι α β) (H : Submodule k (History k V α β)) : Prop where
  equations : H ≤ experiments S
  stable : Stable after H
  faithful : Faithful S H
  closed : (joint H).dualAnnihilator = H.map read

theorem finite_admissible [FiniteDimensional k H] (he : H ≤ experiments S)
    (hs : Stable after H) (hf : Faithful S H) : Admissible S H := by
  haveI : FiniteDimensional k (H.map read) := by
    rw [← H.range_subtype, ← LinearMap.range_comp]
    infer_instance
  exact ⟨he, hs, hf, Subspace.dualCoannihilator_dualAnnihilator_eq⟩

theorem tests_admissible (hl : Local S) (ha : Law S A) (hp : Squares S A)
    (hf : Full S A) (i : ι) : Admissible S (tests S A) := by
  refine ⟨tests_le S A, tests_stable S A, fun j => tests_faithful hl (hf j), ?_⟩
  rw [recover ha hp (hf i), tests_read ha hp (hf i)]

theorem Admissible.full (h : Admissible S H) : Full S (joint H) := by
  intro i x
  have e : joint H ⊔ S.omitted i = ⊤ := by
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    apply eq_bot_iff.mpr
    intro f hf
    have hz := (Submodule.mem_dualAnnihilator f).mp hf
    have hmem : f ∈ (joint H).dualAnnihilator :=
      (Submodule.mem_dualAnnihilator f).mpr fun y hy => hz y (Submodule.mem_sup_left hy)
    rw [h.closed] at hmem
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hmem
    have h0 := h.faithful i g hg fun z hzi => hz z (Submodule.mem_sup_right hzi)
    rw [h0, map_zero]
    exact Submodule.zero_mem _
  have hx : x ∈ joint H ⊔ S.omitted i := by rw [e]; trivial
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  exact ⟨z,hz,by simpa only [add_sub_cancel_right]⟩

/-- Admissible subspaces have no missing continuation. -/
theorem Admissible.recover (h : Admissible S H) (hl : Local S) (i : ι) :
    tests S (joint H) = H := by
  have e : H ≤ tests S (joint H) := (tests_iff h.equations h.stable).mpr le_rfl
  apply le_antisymm _ e
  intro f hf
  have hz : read f ∈ (joint H).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).mpr (hf.2 [])
  rw [h.closed] at hz
  obtain ⟨g,hg,he⟩ := Submodule.mem_map.mp hz
  have hfg := tests_faithful hl (h.full i) _ ((tests S (joint H)).sub_mem hf (e hg))
    (fun z _ => sub_eq_zero.mpr (LinearMap.congr_fun he z).symm)
  exact (sub_eq_zero.mp hfg).symm ▸ hg

/-- The moduli of joint laws with given restrictions, as invariant subspaces
of the same space of scalar responses. All inclusions are reversed. -/
def classification (hl : Local S) (hd : Separate S)
    {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    {A : Submodule k V // Law S A ∧ Full S A} ≃o
      {H : Submodule k (History k V α β) // Admissible S H}ᵒᵈ where
  toFun A := OrderDual.toDual ⟨tests S A.val, tests_admissible hl A.property.1
    (hd.squares A.property.1 A.property.2 hij hil hjl) A.property.2 i⟩
  invFun F := ⟨joint (OrderDual.ofDual F).val, joint_law (OrderDual.ofDual F).property.equations
    (OrderDual.ofDual F).property.stable, (OrderDual.ofDual F).property.full⟩
  left_inv A := Subtype.ext (hd.reconstruction A.property.1 A.property.2 hij hil hjl)
  right_inv F := congrArg OrderDual.toDual
    (Subtype.ext ((OrderDual.ofDual F).property.recover hl i))
  map_rel_iff' := by
    intro A B
    change tests S B.val ≤ tests S A.val ↔ A.val ≤ B.val
    rw [tests_iff (tests_le S B.val) (tests_stable S B.val),
      hd.reconstruction B.property.1 B.property.2 hij hil hjl]

/-- Adjoining data cuts out the largest invariant space of tests that still
vanishes on the data. The subspace D is allowed to have any dimension. -/
theorem adjoin (hd : Separate S) (hf : Full S A) (D : Submodule k V)
    {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    IsLeast {B : Submodule k V | A ≤ B ∧ D ≤ B ∧ Law S B} (joint (tests S (A ⊔ D))) ∧
    IsGreatest {H : Submodule k (History k V α β) |
      H ≤ tests S A ∧ Stable after H ∧ D ≤ joint H} (tests S (A ⊔ D)) := by
  have h := le_joint_tests S (A ⊔ D)
  have hs := tests_stable S (A ⊔ D)
  constructor
  · refine ⟨⟨le_sup_left.trans h, le_sup_right.trans h, joint_law
      (tests_le S (A ⊔ D)) hs⟩, ?_⟩
    rintro B ⟨he, hg, hb⟩
    have hfull : Full S B := by
      intro p x
      obtain ⟨z,hz,hx⟩ := hf p x
      exact ⟨z,hz,he hx⟩
    exact (joint_anti (tests_anti S (sup_le he hg))).trans_eq
      (hd.reconstruction hb hfull hij hil hjl)
  · refine ⟨⟨tests_anti S le_sup_left, hs, le_sup_right.trans h⟩, ?_⟩
    rintro F ⟨he, hT, hg⟩
    have e := he.trans (tests_le S A)
    exact (tests_iff e hT).mpr (sup_le ((tests_iff e hT).mp he) hg)

end
end HTGeometry.ConstraintRelativity.JointLaw
