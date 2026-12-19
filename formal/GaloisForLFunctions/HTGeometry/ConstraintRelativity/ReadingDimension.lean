import Mathlib.RingTheory.Artinian.Module
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ConfigurationRecognition

/-!
# Minimum dimension of a family of simultaneous readings

Let W be a linear subspace of a finite product of finite-dimensional
commutative algebras. Suppose W projects onto each factor, and A is
a unital subalgebra with AW ⊆ W. Then dim A ≤ dim W. Equality holds
exactly for W = uA with u a unit of the product. No assumption on
the size of the field, locality of the factors or existence of a
unit in W is needed.

For each S compare what can change at i while S stays fixed. The
space for A is contained in that for W. Equality of total dimensions
forces equality at every step. These equalities let us build a unit
one factor at a time.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Configuration
open Module RelativeDuality Continuation
noncomputable section
variable {k B ι : Type*} [Field k] [CommRing B] [Algebra k B]
  {D : ι → Type*} [∀ i, CommRing (D i)] [∀ i, Algebra k (D i)]
  {A L H : Subalgebra k B} {π : (i : ι) → B →ₐ[k] D i}

namespace Diagram

/-- In a finite dimensional commutative algebra one can adjust x
by a multiple of 1-ax to obtain a unit. -/
theorem adjust_unit (k : Type*) [Field k] [Algebra k B] [FiniteDimensional k B]
    (x a : B) : ∃ q, IsUnit (x + q * (1-a*x)) := by
  haveI : IsArtinian B B := isArtinian_of_tower k (inferInstance : IsArtinian k B)
  obtain ⟨n,c,hc⟩ := IsArtinian.exists_pow_succ_smul_dvd x (1 : B)
  change x ^ n.succ * c = x^n * 1 at hc
  rw [pow_succ,mul_one,mul_assoc] at hc
  let e := x^n * c^n
  have he : e*(x*c) = e := by
    unfold e
    rw [mul_right_comm,hc]
  have hep (m : ℕ) : e * (x*c)^m = e := by
    induction m with
    | zero => rw [pow_zero,mul_one]
    | succ m ih => rw [pow_succ,← mul_assoc,ih,he]
  have hee : e*e = e := by simpa only [mul_pow] using hep n
  have hxe : x^n * e = x^n := by
    change x^n * (x^n * c^n) = _
    rw [← mul_pow]
    have hp (m : ℕ) : x^n * (x*c)^m = x^n := by
      induction m with
      | zero => rw [pow_zero,mul_one]
      | succ m ih => rw [pow_succ,← mul_assoc,ih,hc]
    exact hp n
  have hf : (1-e)*(a*x)^n = 0 := by
    rw [mul_pow,mul_left_comm,sub_mul,one_mul,mul_comm e,hxe,sub_self,mul_zero]
  obtain ⟨q,hq⟩ := sub_dvd_pow_sub_pow 1 (a*x) n
  rw [one_pow] at hq
  have hfq : 1-e = (1-e)*q*(1-a*x) := by
    rw [mul_assoc,mul_comm q,← hq,mul_sub,mul_one,hf,sub_zero]
  refine ⟨(1-x)*((1-e)*q),?_⟩
  have hform : x + (1-x)*((1-e)*q)*(1-a*x) = x*e+(1-e) := by
    rw [mul_assoc,← hfq]
    ring
  rw [hform]
  apply IsUnit.of_mul_eq_one (c*e+(1-e))
  calc
    _ = (x*c)*(e*e)+(x+c)*(e-e*e)+(1-2*e+e*e) := by ring
    _ = 1 := by rw [hee,mul_comm (x*c),he];ring

variable {W V : Submodule k (Data D)} {A : Subalgebra k (Data D)}

def Onto (W : Submodule k (Data D)) : Prop := ∀ i y, ∃ w ∈ W, w i = y

/-- Simultaneously fix the readings on S at zero. -/
def fixedZero (W : Submodule k (Data D)) (S : Finset ι) : Submodule k (Data D) where
  carrier := {w | w ∈ W ∧ ∀ i ∈ S, w i = 0}
  zero_mem' := ⟨W.zero_mem,fun _ _ => rfl⟩
  add_mem' ha hb := ⟨W.add_mem ha.1 hb.1,fun i hi => by
    rw [Pi.add_apply,ha.2 _ hi,hb.2 _ hi,zero_add]⟩
  smul_mem' c _ ha := ⟨W.smul_mem c ha.1,fun i hi => by
    rw [Pi.smul_apply,ha.2 _ hi,smul_zero]⟩

def nextValue (W : Submodule k (Data D)) (S : Finset ι) (i : ι) :
    fixedZero W S →ₗ[k] D i where
  toFun w := w.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def changes (W : Submodule k (Data D)) (S : Finset ι) (i : ι) :=
  LinearMap.range (nextValue W S i)

theorem change_iff {S : Finset ι} {i : ι} {x : D i} :
    x ∈ changes W S i ↔ ∃ w ∈ W, (∀ j ∈ S, w j = 0) ∧ w i = x :=
  ⟨fun ⟨w,h⟩ => ⟨w.val,w.property.1,w.property.2,h⟩,
    fun ⟨w,h,g,e⟩ => ⟨⟨w,h,g⟩,e⟩⟩

theorem change_le (ha : A ≤ stabilizer W) (hw : Onto W) (S : Finset ι) (i : ι) :
    changes A.toSubmodule S i ≤ changes W S i := by
  intro x hx
  obtain ⟨a,h,he,rfl⟩ := change_iff.mp hx
  obtain ⟨w,hw',hw1⟩ := hw i 1
  exact change_iff.mpr ⟨a*w,ha h _ hw',fun j hj => by rw [Pi.mul_apply,he j hj,zero_mul],
    by rw [Pi.mul_apply,hw1,mul_one]⟩

variable [Fintype ι] [∀ i, FiniteDimensional k (D i)]

omit [Fintype ι] [∀ i, FiniteDimensional k (D i)] in
theorem zero_empty (W : Submodule k (Data D)) : fixedZero W ∅ = W := by
  ext w
  exact ⟨fun h => h.1,fun h => ⟨h,fun _ hi => (Finset.notMem_empty _ hi).elim⟩⟩

omit [∀ i, FiniteDimensional k (D i)] in
theorem zero_all (W : Submodule k (Data D)) : fixedZero W Finset.univ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  exact fun w hw => funext fun i => hw.2 i (Finset.mem_univ _)

section
variable [DecidableEq ι]

theorem change_size (W : Submodule k (Data D)) (S : Finset ι) (i : ι) :
    finrank k (changes W S i) + finrank k (fixedZero W (insert i S)) =
      finrank k (fixedZero W S) := by
  let E : LinearMap.ker (nextValue W S i) ≃ₗ[k] fixedZero W (insert i S) := {
    toFun w := ⟨w.val.val,w.val.property.1,fun j hj => by
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact w.property
      · exact w.val.property.2 j h⟩
    invFun w := ⟨⟨w.val,w.property.1,fun j h =>
      w.property.2 j (Finset.mem_insert_of_mem h)⟩,w.property.2 _ (Finset.mem_insert_self _ _)⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  rw [← E.finrank_eq]
  exact (nextValue W S i).finrank_range_add_finrank_ker

/-- The excess of the dimension of the readings over that of the
multipliers can only decrease on fixing more sites. -/
theorem decrease (ha : A ≤ stabilizer W) (hw : Onto W) (S T : Finset ι) :
    finrank k (fixedZero A.toSubmodule S) + finrank k (fixedZero W (T ∪ S)) ≤
      finrank k (fixedZero W S) + finrank k (fixedZero A.toSubmodule (T ∪ S)) := by
  induction T using Finset.induction_on with
  | empty => rw [Finset.empty_union,add_comm]
  | @insert i T _ ih =>
    rw [Finset.insert_union]
    have h := Submodule.finrank_mono (change_le ha hw (T ∪ S) i)
    have hv := change_size A.toSubmodule (T ∪ S) i
    have hW := change_size W (T ∪ S) i
    omega

end

theorem fixed_bound (ha : A ≤ stabilizer W) (hw : Onto W) (S : Finset ι) :
    finrank k (fixedZero A.toSubmodule S) ≤ finrank k (fixedZero W S) := by
  classical
  have h := decrease ha hw S Finset.univ
  have he : Finset.univ ∪ S = Finset.univ := by ext i; simp only [Finset.mem_union,
    Finset.mem_univ,true_or]
  rw [he,zero_all,zero_all] at h
  exact Nat.le_of_add_le_add_right h

theorem dimension (ha : A ≤ stabilizer W) (hw : Onto W) :
    finrank k A ≤ finrank k W := by
  have h := fixed_bound ha hw ∅
  rw [zero_empty,zero_empty] at h
  exact h

theorem fixed_eq (ha : A ≤ stabilizer W) (hw : Onto W)
    (h : finrank k W ≤ finrank k A) (S : Finset ι) :
    finrank k (fixedZero A.toSubmodule S) = finrank k (fixedZero W S) := by
  classical
  have hm := decrease ha hw ∅ S
  rw [Finset.union_empty,zero_empty,zero_empty] at hm
  have h' : finrank k W ≤ finrank k A.toSubmodule := h
  exact le_antisymm (fixed_bound ha hw _) (by omega)

theorem saturated (ha : A ≤ stabilizer W) (hw : Onto W)
    (h : finrank k W ≤ finrank k A) (S : Finset ι) (i : ι) :
    changes A.toSubmodule S i = changes W S i := by
  classical
  apply Submodule.eq_of_le_of_finrank_le (change_le ha hw _ _)
  have hv := change_size A.toSubmodule S i
  rw [fixed_eq ha hw h,fixed_eq ha hw h] at hv
  have hm := change_size W S i
  omega

/-- On any set where a reading is invertible, all readings are its
multiples, with one multiplier on the whole set. -/
theorem local_multiple (ha : A ≤ stabilizer W) (hw : Onto W)
    (h : finrank k W ≤ finrank k A) {u v : Data D} (hu : u ∈ W) (hv : v ∈ W)
    {S : Finset ι} (hs : ∀ i ∈ S, IsUnit (u i)) :
    ∃ a ∈ A, ∀ i ∈ S, v i = a i * u i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,A.zero_mem,fun _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert i S _ ih =>
    obtain ⟨a,ha',he⟩ := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
    obtain ⟨c,hc⟩ := hs i (Finset.mem_insert_self _ _)
    have hv' : v i - a i * u i ∈ changes W S i := by
      refine change_iff.mpr ⟨v-a*u,W.sub_mem hv (ha ha' _ hu),?_,rfl⟩
      intro j hj
      rw [Pi.sub_apply,Pi.mul_apply,he j hj,sub_self]
    rw [← saturated ha hw h] at hv'
    obtain ⟨b,hb,hb0,hbi⟩ := change_iff.mp hv'
    obtain ⟨w,hw',hwi⟩ := hw i (↑c⁻¹)
    have hm : b i * w i ∈ changes W S i := by
      refine change_iff.mpr ⟨b*w,ha hb _ hw',?_,rfl⟩
      intro j hj
      rw [Pi.mul_apply,hb0 j hj,zero_mul]
    rw [← saturated ha hw h] at hm
    obtain ⟨d,hd,hd0,hdi⟩ := change_iff.mp hm
    refine ⟨a+d,A.add_mem ha' hd,?_⟩
    intro j hj
    rw [Pi.add_apply]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [add_mul,hdi,mul_assoc,hwi,← hc,Units.inv_mul,mul_one,hbi,hc,add_sub_cancel]
    · rw [hd0 j hj,add_zero,he j hj]

theorem simultaneously (ha : A ≤ stabilizer W) (hw : Onto W)
    (h : finrank k W ≤ finrank k A) (S : Finset ι) :
    ∃ u ∈ W, ∀ i ∈ S, IsUnit (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,W.zero_mem,fun _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert i S _ ih =>
    obtain ⟨u,hu,hs⟩ := ih
    obtain ⟨v,hv,hvi⟩ := hw i 1
    obtain ⟨a,ha',he⟩ := local_multiple ha hw h hu hv hs
    have hv' : 1 - a i * u i ∈ changes W S i := by
      refine change_iff.mpr ⟨v-a*u,W.sub_mem hv (ha ha' _ hu),?_,?_⟩
      · intro j hj
        rw [Pi.sub_apply,Pi.mul_apply,he j hj,sub_self]
      · rw [Pi.sub_apply,Pi.mul_apply,hvi]
    rw [← saturated ha hw h] at hv'
    obtain ⟨b,hb,hb0,hbi⟩ := change_iff.mp hv'
    obtain ⟨q,hq⟩ := adjust_unit k (u i) (a i)
    obtain ⟨w,hw',hwi⟩ := hw i q
    refine ⟨u+b*w,W.add_mem hu (ha hb _ hw'),?_⟩
    intro j hj
    rw [Pi.add_apply,Pi.mul_apply]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [hbi,hwi,mul_comm];exact hq
    · rw [hb0 j hj,zero_mul,add_zero];exact hs j hj

def Scaled (A : Subalgebra k (Data D)) (W : Submodule k (Data D)) (u : Data D) :=
  (∀ i, IsUnit (u i)) ∧ ∀ w, w ∈ W ↔ ∃ a ∈ A, a * u = w

omit [Fintype ι] [∀ i, FiniteDimensional k (D i)] in
theorem Scaled.stabilizes {u : Data D} (hu : Scaled A W u) : stabilizer W = A := by
  apply le_antisymm
  · intro b hb
    have h : u ∈ W := (hu.2 _).mpr ⟨1,A.one_mem,one_mul u⟩
    obtain ⟨a,ha,he⟩ := (hu.2 _).mp (hb _ h)
    have heq : a = b := funext fun i => (hu.1 i).mul_left_inj.mp (congrFun he i)
    exact heq ▸ ha
  · intro b hb w hw
    obtain ⟨a,ha,rfl⟩ := (hu.2 _).mp hw
    exact (hu.2 _).mpr ⟨b*a,A.mul_mem hb ha,mul_assoc _ _ _⟩

omit [Fintype ι] [∀ i, FiniteDimensional k (D i)] in
theorem Scaled.size {u : Data D} (hu : Scaled A W u) : finrank k A = finrank k W := by
  let f : A →ₗ[k] Data D := (LinearMap.mul k (Data D) u).comp A.val.toLinearMap
  have hi : Function.Injective f := by
    intro a b h
    exact Subtype.ext (funext fun i => (hu.1 i).mul_right_inj.mp (congrFun h i))
  have he : LinearMap.range f = W := by
    ext v
    rw [hu.2 v]
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a.val,a.property,mul_comm _ _⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨a,ha⟩,mul_comm _ _⟩
  rw [← he]
  exact (LinearMap.finrank_range_of_inj hi).symm

/-- Rigidity at equality, including finite base fields. -/
theorem rigid (ha : A ≤ stabilizer W) (hw : Onto W) :
    finrank k W ≤ finrank k A ↔ ∃ u, Scaled A W u := by
  constructor
  · intro h
    obtain ⟨u,hu,hs⟩ := simultaneously ha hw h Finset.univ
    refine ⟨u,fun i => hs i (Finset.mem_univ _),fun v => ?_⟩
    constructor
    · intro hv
      obtain ⟨a,ha',he⟩ := local_multiple ha hw h hu hv hs
      exact ⟨a,ha',funext fun i => (he i (Finset.mem_univ _)).symm⟩
    · rintro ⟨a,ha',rfl⟩
      exact ha ha' _ hu
  · rintro ⟨_,h⟩
    exact h.size.ge

end Diagram

end
end HTGeometry.ConstraintRelativity.Detector.Configuration
