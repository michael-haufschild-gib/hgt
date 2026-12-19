import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Second order response algebras with identical proper images

After removing a common constant, a response modulo t³ is a pair (u,v)
representing tu+t²v. Let U be the space of possible u and W the space of v
when u vanishes. Distinct algebras with the same U and W and all the same
proper restrictions force W to be a hyperplane. Its defining functional h
makes U isotropic for (x,y) ↦ h(xy). A linear equation h(v) = β(u) then
classifies the remaining freedom. The coordinates where h vanishes are
exactly the ones on which a first order correction must be available.
-/

namespace HTGeometry.ConstraintRelativity.SecondOrder
open Module
noncomputable section

variable {k ι : Type*} [Field k]

abbrev V (k ι : Type*) := ι → k
abbrev Relation (k ι : Type*) [Field k] := Submodule k (V k ι × V k ι)

/-- The first leading space. -/
def first (G : Relation k ι) : Submodule k (V k ι) :=
  G.map (LinearMap.fst k _ _)

/-- The next leading space, obtained by setting the first term to zero. -/
def second (G : Relation k ι) : Submodule k (V k ι) :=
  G.comap (LinearMap.inr k _ _)

theorem mem_first {G : Relation k ι} {u : V k ι} :
    u ∈ first G ↔ ∃ v, (u,v) ∈ G := by
  constructor
  · rintro ⟨⟨x,y⟩,h,e⟩
    change x = u at e
    exact ⟨y,e ▸ h⟩
  · rintro ⟨y,hy⟩
    exact ⟨(u,y),hy,rfl⟩

theorem mem_second {G : Relation k ι} {v : V k ι} :
    v ∈ second G ↔ ((0 : V k ι),v) ∈ G := Iff.rfl

/-- The diagonal parameter t is present. Products of two zero-constant
responses are t² times the product of their linear coefficients. -/
def Closed (G : Relation k ι) : Prop :=
  ((1 : V k ι),0) ∈ G ∧ ∀ u ∈ first G, ∀ w ∈ first G, u*w ∈ second G

theorem Closed.first_le {G : Relation k ι} (hg : Closed G) : first G ≤ second G := by
  intro u hu
  simpa only [mul_one] using hg.2 u hu 1 (mem_first.mpr ⟨0,hg.1⟩)

/-- This condition is precisely multiplication closure after adjoining
the common constant. -/
theorem closed_iff (G : Relation k ι) : Closed G ↔ ((1 : V k ι),0) ∈ G ∧
    ∀ (a b : k) (x y : V k ι × V k ι), x ∈ G → y ∈ G →
      (a • y.1 + b • x.1, a • y.2 + b • x.2 + x.1*y.1) ∈ G := by
  constructor
  · rintro ⟨h,hg⟩
    refine ⟨h,fun a b x y hx hy => ?_⟩
    have hm := mem_second.mp (hg x.1 (mem_first.mpr ⟨_,hx⟩) y.1 (mem_first.mpr ⟨_,hy⟩))
    have he := G.add_mem (G.add_mem (G.smul_mem a hy) (G.smul_mem b hx)) hm
    cases x; cases y
    simpa only [Prod.smul_mk,Prod.mk_add_mk,add_zero] using he
  · rintro ⟨h,hg⟩
    refine ⟨h,?_⟩
    intro u hu w hw
    obtain ⟨v,hv⟩ := mem_first.mp hu
    obtain ⟨z,hz⟩ := mem_first.mp hw
    exact mem_second.mpr (by simpa using hg 0 0 (u,v) (w,z) hv hz)

/-- All observations on the indicated set, with no constraints outside it. -/
def imageOn (G : Relation k ι) (S : Set ι) : Set (V k ι × V k ι) :=
  {p | ∃ q ∈ G, Set.EqOn q.1 p.1 S ∧ Set.EqOn q.2 p.2 S}

def SameProper (G H : Relation k ι) : Prop :=
  ∀ S, S ≠ Set.univ → imageOn G S = imageOn H S

theorem SameProper.symm {G H : Relation k ι} (h : SameProper G H) : SameProper H G :=
  fun S hS => (h S hS).symm

/-- Coupling of two consecutive coefficients by one scalar equation. -/
def relation (U : Submodule k (V k ι)) (h β : V k ι →ₗ[k] k) : Relation k ι where
  carrier := {p | p.1 ∈ U ∧ h p.2 = β p.1}
  zero_mem' := ⟨U.zero_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨U.add_mem hx hy,by simp [hx',hy']⟩
  smul_mem' := by
    rintro a x ⟨hx,hx'⟩
    exact ⟨U.smul_mem a hx,by simp [hx']⟩

theorem mem_relation {U : Submodule k (V k ι)} {h β : V k ι →ₗ[k] k} {u v} :
    (u,v) ∈ relation U h β ↔ u ∈ U ∧ h v = β u := Iff.rfl

theorem second_relation (U : Submodule k (V k ι)) (h β : V k ι →ₗ[k] k) :
    second (relation U h β) = LinearMap.ker h := by
  ext v
  rw [mem_second,mem_relation,LinearMap.mem_ker,map_zero]
  simp

private theorem exists_unit (h : V k ι →ₗ[k] k) (hh : h ≠ 0) :
    ∃ d, h d = 1 := by
  obtain ⟨x,hx⟩ := not_forall.mp (fun e : ∀ x, h x = 0 => hh (LinearMap.ext e))
  exact ⟨(h x)⁻¹ • x,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hx]⟩

theorem first_relation (U : Submodule k (V k ι)) {h : V k ι →ₗ[k] k} (hh : h ≠ 0)
    (β : V k ι →ₗ[k] k) : first (relation U h β) = U := by
  obtain ⟨d,hd⟩ := exists_unit _ hh
  ext u
  rw [mem_first]
  constructor
  · rintro ⟨v,hv⟩
    exact hv.1
  · intro hu
    exact ⟨β u • d,hu,by simp [hd]⟩

/-- Only the restriction of the functional β to U matters. -/
theorem relation_eq_iff (U : Submodule k (V k ι)) {h : V k ι →ₗ[k] k} (hh : h ≠ 0)
    (β γ : V k ι →ₗ[k] k) :
    relation U h β = relation U h γ ↔ ∀ u ∈ U, β u = γ u := by
  constructor
  · intro e u hu
    rw [← first_relation U hh β] at hu
    obtain ⟨v,hv⟩ := mem_first.mp hu
    exact hv.2.symm.trans ((show (u,v) ∈ relation U h γ by rwa [← e]).2)
  · intro e
    apply SetLike.ext
    rintro ⟨u,v⟩
    rw [mem_relation,mem_relation]
    exact ⟨fun ⟨hu,hv⟩ => ⟨hu,hv.trans (e u hu)⟩, fun ⟨hu,hv⟩ => ⟨hu,hv.trans (e u hu).symm⟩⟩

/-- The multiplicative condition is precisely total isotropy for the
diagonal form h(xy), together with the fixed diagonal parameter. -/
theorem closed_relation_iff (U : Submodule k (V k ι)) {h : V k ι →ₗ[k] k} (hh : h ≠ 0)
    (β : V k ι →ₗ[k] k) :
    Closed (relation U h β) ↔ (1 : V k ι) ∈ U ∧ β 1 = 0 ∧
      ∀ u ∈ U, ∀ v ∈ U, h (u*v) = 0 := by
  rw [Closed,first_relation U hh,second_relation,mem_relation,map_zero]
  simp only [LinearMap.mem_ker,eq_comm (a := (0:k)),and_assoc]

/-- Once the second space is a hyperplane, the relation is determined by
a functional on the first space. -/
theorem normal_form (G : Relation k ι) (h : V k ι →ₗ[k] k) (hw : second G = LinearMap.ker h) :
    ∃ β, G = relation (first G) h β := by
  have lift (u : first G) : ∃ v, (u.val,v) ∈ G := mem_first.mp u.property
  choose v hv using lift
  have val (u : first G) (w : V k ι) (e : (u.val,w) ∈ G) : h w = h (v u) := by
    have h' : w - v u ∈ second G := by
      rw [mem_second]
      simpa only [Prod.mk_sub_mk,sub_self] using G.sub_mem e (hv u)
    rwa [hw,LinearMap.mem_ker,map_sub,sub_eq_zero] at h'
  let f : first G →ₗ[k] k :=
    { toFun := fun u => h (v u)
      map_add' := fun a b => by
        rw [← map_add]
        exact (val (a+b) _ (G.add_mem (hv a) (hv b))).symm
      map_smul' := fun c a => by
        rw [RingHom.id_apply,← map_smul]
        exact (val (c • a) _ (G.smul_mem c (hv a))).symm }
  obtain ⟨β,e⟩ := f.exists_extend
  have hβ (u : first G) : β u.val = h (v u) := LinearMap.congr_fun e u
  refine ⟨β,?_⟩
  apply SetLike.ext
  rintro ⟨u,w⟩
  rw [mem_relation]
  constructor
  · intro p
    have hu : u ∈ first G := mem_first.mpr ⟨w,p⟩
    exact ⟨hu,(val ⟨u,hu⟩ w p).trans (hβ ⟨u,hu⟩).symm⟩
  · rintro ⟨hu,he⟩
    let a : first G := ⟨u,hu⟩
    have hd : (0,w-v a) ∈ G := by
      rw [← mem_second,hw,LinearMap.mem_ker,map_sub,sub_eq_zero]
      exact he.trans (hβ a)
    simpa only [Prod.mk_add_mk,add_zero,add_sub_cancel,a] using G.add_mem (hv a) hd


variable [DecidableEq ι]

/-- A unit perturbation on one labelled branch. -/
def axis (k : Type*) [Field k] (i : ι) : V k ι := fun j => if j = i then 1 else 0

theorem axis_self (i : ι) : axis k i i = 1 := by simp [axis]

theorem axis_other {i j : ι} (h : j ≠ i) : axis k i j = 0 := if_neg h

theorem sum_axes [Fintype ι] (v : V k ι) : ∑ i, v i • axis k i = v := by
  funext j
  simp [Finset.sum_apply,axis,mul_ite]

/-- On any coordinate which is already free at second order, changing the
linear term there can generate a nonzero missing second coefficient. -/
def Active (G : Relation k ι) : Prop :=
  ∀ i, axis k i ∈ second G → ∃ v, (axis k i,v) ∈ G ∧ v ∉ second G

theorem active_relation_iff (U : Submodule k (V k ι)) {h : V k ι →ₗ[k] k}
    (hh : h ≠ 0) (β : V k ι →ₗ[k] k) :
    Active (relation U h β) ↔ ∀ i, h (axis k i) = 0 →
      axis k i ∈ U ∧ β (axis k i) ≠ 0 := by
  unfold Active
  simp only [second_relation,LinearMap.mem_ker,mem_relation]
  constructor
  · intro a i hi
    obtain ⟨v,⟨hu,e⟩,hv⟩ := a i hi
    exact ⟨hu,e ▸ hv⟩
  · intro a i hi
    obtain ⟨hu,he⟩ := a i hi
    obtain ⟨v,hv⟩ := exists_unit _ hh
    exact ⟨β (axis k i) • v,⟨hu,by simp [hv]⟩,by simp [hv,he]⟩

private theorem copy_axis {G H : Relation k ι} (hs : SameProper G H)
    {u v : V k ι} (hp : (u,v) ∈ G) (i : ι) :
    ∃ a b : k, (u+a • axis k i,v+b • axis k i) ∈ H := by
  let S := {j | j ≠ i}
  have hS : S ≠ Set.univ := (Set.ne_univ_iff_exists_notMem S).mpr ⟨i,fun h => h rfl⟩
  have h : (u,v) ∈ imageOn G S := ⟨_,hp,fun _ _ => rfl,fun _ _ => rfl⟩
  rw [hs S hS] at h
  obtain ⟨⟨x,y⟩,he,hx,hy⟩ := h
  have eq (p q : V k ι) (h : Set.EqOn p q S) : q + (p i-q i) • axis k i = p := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [axis]
    · simp [axis,hj,h (show j ∈ S from hj)]
  exact ⟨x i-u i,y i-v i,by rw [eq x u hx,eq y v hy]; exact he⟩

omit [DecidableEq ι] in
private theorem eq_of_le {G H : Relation k ι} (hu : first G = first H)
    (hw : second G = second H) (hle : G ≤ H) : G = H := by
  apply le_antisymm hle
  rintro ⟨u,v⟩ hp
  have h : u ∈ first G := hu.symm ▸ mem_first.mpr ⟨v,hp⟩
  obtain ⟨w,e⟩ := mem_first.mp h
  have hz : v-w ∈ second G := by
    rw [hw,mem_second]
    simpa using H.sub_mem hp (hle e)
  simpa using G.add_mem e (mem_second.mp hz)

/-- A discrepancy with matching first terms can be corrected at any
single missing site. The same discrepancy works on all sites. -/
private theorem common_change {G H : Relation k ι} (hu : first G = first H)
    (hw : second G = second H) (hne : G ≠ H) (hs : SameProper G H) :
    ∃ d, d ∉ second H ∧ ∀ i, ∃ a b : k, (a • axis k i,d+b • axis k i) ∈ H := by
  have hx : ¬G ≤ H := fun h => hne (eq_of_le hu hw h)
  have hwit : ∃ p, p ∈ G ∧ p ∉ H := by
    by_contra! h
    exact hx (fun x hx => h x hx)
  obtain ⟨⟨u,v⟩,hg,hh⟩ := hwit
  have h : u ∈ first H := hu ▸ mem_first.mpr ⟨v,hg⟩
  obtain ⟨w,hw'⟩ := mem_first.mp h
  refine ⟨v-w,?_,?_⟩
  · intro e
    apply hh
    simpa using H.add_mem hw' (mem_second.mp e)
  · intro i
    obtain ⟨a,b,he⟩ := copy_axis hs hg i
    refine ⟨a,b,?_⟩
    simpa only [Prod.mk_sub_mk, add_sub_cancel_left,add_sub_right_comm] using H.sub_mem he hw'

private theorem active_of_change (G : Relation k ι) {d : V k ι} (hd : d ∉ second G)
    (hc : ∀ i, ∃ a b : k, (a • axis k i,d+b • axis k i) ∈ G) : Active G := by
  intro i hi
  obtain ⟨a,b,h⟩ := hc i
  have he : (a • axis k i,d) ∈ G := by
    simpa using G.sub_mem h (mem_second.mp ((second G).smul_mem b hi))
  have ha : a ≠ 0 := by
    rintro rfl
    exact hd (mem_second.mpr (by simpa using he))
  refine ⟨a⁻¹ • d,?_,?_⟩
  · simpa only [Prod.smul_mk,inv_smul_smul₀ ha] using G.smul_mem a⁻¹ he
  · exact mt ((second G).smul_mem_iff (inv_ne_zero ha)).mp hd

omit [DecidableEq ι] in
private theorem separator (W : Submodule k (V k ι)) {d : V k ι} (hd : d ∉ W) :
    ∃ h : V k ι →ₗ[k] k, W ≤ LinearMap.ker h ∧ h d ≠ 0 := by
  have he : W.mkQ d ≠ 0 := by
    rw [Submodule.mkQ_apply,Ne,Submodule.Quotient.mk_eq_zero]
    exact hd
  obtain ⟨f,hf⟩ := not_forall.mp (mt (forall_dual_apply_eq_zero_iff k (W.mkQ d)).mp he)
  refine ⟨f.comp W.mkQ,?_,hf⟩
  intro x hx
  rw [LinearMap.mem_ker,LinearMap.comp_apply,Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero W).mpr hx,map_zero]

/-- Modulo the second space each coordinate direction is a multiple of
the common missing coefficient d. -/
private theorem collinear_axis (G : Relation k ι) (hg : Closed G) (d : V k ι)
    (hc : ∀ i, ∃ a b : k, (a • axis k i,d+b • axis k i) ∈ G)
    (h : V k ι →ₗ[k] k) (hl : second G ≤ LinearMap.ker h) (i : ι) :
    h d • axis k i - h (axis k i) • d ∈ second G := by
  obtain ⟨a,b,hc'⟩ := hc i
  by_cases ha : a = 0
  · subst a
    have he : d + b • axis k i ∈ second G := mem_second.mpr (by simpa using hc')
    have hz := LinearMap.mem_ker.mp (hl he)
    rw [map_add,map_smul,smul_eq_mul] at hz
    have e : h d = -(b*h (axis k i)) := by linear_combination hz
    rw [e]
    convert (second G).smul_mem (-(h (axis k i))) he using 1
    module
  · have hi := hg.first_le (((first G).smul_mem_iff ha).mp (mem_first.mpr ⟨_,hc'⟩))
    rw [LinearMap.mem_ker.mp (hl hi),zero_smul,sub_zero]
    exact (second G).smul_mem _ hi

private theorem hyperplane [Fintype ι] (G : Relation k ι) (hg : Closed G)
    {d : V k ι} (hd : d ∉ second G)
    (hc : ∀ i, ∃ a b : k, (a • axis k i,d+b • axis k i) ∈ G) :
    ∃ h : V k ι →ₗ[k] k, h ≠ 0 ∧ second G = LinearMap.ker h := by
  obtain ⟨h,hl,hn⟩ := separator _ hd
  refine ⟨h,fun e => hn (by rw [e]; rfl),le_antisymm hl ?_⟩
  intro v hv
  have e : h d • v - h v • d ∈ second G := by
    rw [← sum_axes v,map_sum,Finset.smul_sum,Finset.sum_smul,← Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul,smul_eq_mul]
    convert (second G).smul_mem (v i) (collinear_axis G hg d hc h hl i) using 1
    module
  rw [LinearMap.mem_ker.mp hv,zero_smul,sub_zero] at e
  exact ((second G).smul_mem_iff hn).mp e

private theorem correct_at (G : Relation k ι) {h : V k ι →ₗ[k] k}
    (hw : second G = LinearMap.ker h) (ha : Active G) (i : ι) (d : V k ι) :
    ∃ a b : k, (a • axis k i,d+b • axis k i) ∈ G := by
  by_cases hi : axis k i ∈ second G
  · obtain ⟨v,hv,hn⟩ := ha i hi
    rw [hw,LinearMap.mem_ker] at hn
    let c := h d / h v
    have he : d - c • v ∈ second G := by
      rw [hw,LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]
    exact ⟨c,0,by simpa using G.add_mem (G.smul_mem c hv) (mem_second.mp he)⟩
  · rw [hw,LinearMap.mem_ker] at hi
    refine ⟨0,-h d / h (axis k i),?_⟩
    rw [zero_smul,← mem_second,hw,LinearMap.mem_ker,map_add,map_smul,smul_eq_mul,
      div_mul_cancel₀ _ hi,add_neg_cancel]

private theorem image_le {G H : Relation k ι} (hu : first G ≤ first H)
    {h : V k ι →ₗ[k] k} (hw : second H = LinearMap.ker h) (ha : Active H)
    {S : Set ι} (hs : S ≠ Set.univ) : imageOn G S ⊆ imageOn H S := by
  obtain ⟨i,hi⟩ := (Set.ne_univ_iff_exists_notMem S).mp hs
  rintro p ⟨⟨u,v⟩,hg,he,hf⟩
  obtain ⟨w,hg'⟩ := mem_first.mp (hu (mem_first.mpr ⟨v,hg⟩))
  obtain ⟨a,b,hc⟩ := correct_at H hw ha i (v-w)
  have hx := H.add_mem hg' hc
  refine ⟨_,hx,?_,?_⟩
  · intro j hj
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    simpa [axis,hji] using he hj
  · intro j hj
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    simpa [axis,hji] using hf hj

/-- Classification of *all* distinct pairs at fixed leading spaces.
Coincidence of every proper image forces codimension one. Conversely the
hyperplane and the correction condition suffice on every proper subset. -/
theorem sameProper_iff [Fintype ι] {G H : Relation k ι}
    (hg : Closed G) (hu : first G = first H) (hw : second G = second H) (hne : G ≠ H) :
    SameProper G H ↔
      (∃ h : V k ι →ₗ[k] k, h ≠ 0 ∧ second G = LinearMap.ker h) ∧ Active G ∧ Active H := by
  constructor
  · intro hs
    obtain ⟨d,hd,hc⟩ := common_change hu.symm hw.symm (Ne.symm hne) hs.symm
    obtain ⟨e,he,hc'⟩ := common_change hu hw hne hs
    exact ⟨hyperplane G hg hd hc,active_of_change G hd hc,active_of_change H he hc'⟩
  · rintro ⟨⟨h,_,hh⟩,ha,hb⟩ S hs
    exact Set.Subset.antisymm (image_le hu.le (hw.symm.trans hh) hb hs)
      (image_le hu.ge hh ha hs)


/-- The hyperplane polarizes the first space. The linear coupling vanishes
on constants and is nonzero on every coordinate in the radical. -/
def Parameters (U : Submodule k (V k ι)) (h β : V k ι →ₗ[k] k) : Prop :=
  (1 : V k ι) ∈ U ∧ β 1 = 0 ∧ (∀ u ∈ U, ∀ v ∈ U, h (u*v) = 0) ∧
  ∀ i, h (axis k i) = 0 → axis k i ∈ U ∧ β (axis k i) ≠ 0

theorem parameters_iff (U : Submodule k (V k ι)) {h : V k ι →ₗ[k] k}
    (hh : h ≠ 0) (β : V k ι →ₗ[k] k) :
    Parameters U h β ↔ Closed (relation U h β) ∧ Active (relation U h β) := by
  rw [closed_relation_iff U hh,active_relation_iff U hh]
  simp only [Parameters,and_assoc]

/-- Complete description of the fibre over the two leading spaces and
every proper image, whenever that fibre has more than one point. -/
theorem classify [Fintype ι] {G H : Relation k ι} (hne : G ≠ H) :
    Closed G ∧ Closed H ∧ first G = first H ∧ second G = second H ∧ SameProper G H ↔
    ∃ U h β γ, h ≠ 0 ∧ Parameters U h β ∧ Parameters U h γ ∧
      G = relation U h β ∧ H = relation U h γ := by
  constructor
  · rintro ⟨hg,hh,hu,hw,hs⟩
    obtain ⟨⟨h,hn,he⟩,ha,hb⟩ := (sameProper_iff hg hu hw hne).mp hs
    obtain ⟨β,e⟩ := normal_form G h he
    obtain ⟨γ,f⟩ := normal_form H h (hw.symm.trans he)
    rw [← hu] at f
    refine ⟨first G,h,β,γ,hn,?_,?_,e,f⟩
    · rw [parameters_iff _ hn,← e]
      exact ⟨hg,ha⟩
    · rw [parameters_iff _ hn,← f]
      exact ⟨hh,hb⟩
  · rintro ⟨U,h,β,γ,hn,ha,hb,rfl,rfl⟩
    obtain ⟨hg,ha⟩ := (parameters_iff U hn β).mp ha
    obtain ⟨hh,hb⟩ := (parameters_iff U hn γ).mp hb
    have hu := (first_relation U hn β).trans (first_relation U hn γ).symm
    have hw := (second_relation U h β).trans (second_relation U h γ).symm
    exact ⟨hg,hh,hu,hw,(sameProper_iff hg hu hw hne).mpr
      ⟨⟨h,hn,second_relation U h β⟩,ha,hb⟩⟩

/-- Under t ↦ at+bt² a common change of scale multiplies all the
couplings by a. Its quadratic part cancels by isotropy. -/
theorem change_parameter {U : Submodule k (V k ι)} {h β : V k ι →ₗ[k] k}
    (hp : Parameters U h β) {a : k} (ha : a ≠ 0) (b : k) (u v : V k ι) :
    (a • u,a^2 • v + b • u) ∈ relation U h (a • β) ↔ (u,v) ∈ relation U h β := by
  rw [mem_relation,mem_relation,U.smul_mem_iff ha]
  refine and_congr_right fun hu => ?_
  have hz : h u = 0 := by simpa using hp.2.2.1 u hu 1 hp.1
  rw [map_add,map_smul,map_smul,hz,smul_zero,add_zero,LinearMap.smul_apply,map_smul]
  simp only [smul_eq_mul,← mul_assoc,← sq]
  exact mul_right_inj' (pow_ne_zero 2 ha)

end
end HTGeometry.ConstraintRelativity.SecondOrder
