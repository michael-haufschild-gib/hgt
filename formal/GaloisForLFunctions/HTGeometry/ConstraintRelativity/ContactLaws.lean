import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic.Ring

/-!
# Polynomial branches with all proper images prescribed

A compatible tuple has entries f + p zᵢ. A law is a k-subalgebra
having exactly these images after deleting any one entry. A family
of laws is parametrized by a monic g dividing p, a velocity v and
unit weights uᵢ modulo g. Choose a reference site o and put uₒ = 1.
The one equation on the parameters is ∑ uᵢ = v p' modulo g.
It makes v f' + ∑ uᵢ zᵢ independent of the choice of f.
Its kernel is a law. The prescription uses only scalar constants,
so the common polynomial coordinate need not belong to the law.
-/

namespace HTGeometry.ConstraintRelativity.Contact
open Polynomial Module
noncomputable section
variable {k ι : Type*} [Field k]

abbrev Branches (k ι : Type*) [Field k] := ι → k[X]

def diag (ι : Type*) (f : k[X]) : Branches k ι := fun _ => f

def tuple (p f : k[X]) (z : Branches k ι) : Branches k ι :=
  fun i => f + p*z i

def Compatible (p : k[X]) (x : Branches k ι) := ∃ f z, x = tuple p f z

/-- After any deletion one may prescribe all the remaining entries
subject only to their pairwise congruences modulo p. -/
def Proper (p : k[X]) (A : Subalgebra k (Branches k ι)) :=
  (∀ x ∈ A, Compatible p x) ∧
    ∀ x, Compatible p x → ∀ i : ι, ∃ y ∈ A, ∀ j, j ≠ i → y j = x j

variable {p g f : k[X]} {A : Subalgebra k (Branches k ι)} {x y : Branches k ι}

theorem Compatible.dvd (hx : Compatible p x) (i j : ι) : p ∣ x i - x j := by
  obtain ⟨a,b,rfl⟩ := hx
  exact ⟨b i - b j,by simp only [tuple]; ring⟩

theorem compatible_iff (o : ι) : Compatible p x ↔ ∀ i, p ∣ x i - x o := by
  refine ⟨fun h i => h.dvd i o,fun h => ?_⟩
  choose z hz using h
  exact ⟨x o,z,funext fun i => by rw [tuple,← hz i];ring⟩

theorem compatible_diag (p f : k[X]) : Compatible p (diag ι f) :=
  ⟨f,0,by ext i; simp [tuple,diag]⟩

variable [DecidableEq ι]

def spike (p : k[X]) (i : ι) (b : k[X]) : Branches k ι := Pi.single i (p*b)

theorem spike_eq (p : k[X]) (i : ι) (c : k[X]) :
    spike p i c = tuple p 0 (Pi.single i c) := by
  funext j
  simp [spike,tuple,Pi.single_apply,mul_ite]

theorem compatible_spike (p : k[X]) (i : ι) (c : k[X]) :
    Compatible p (spike p i c) := ⟨_,_,spike_eq p i c⟩

theorem spike_mul (p : k[X]) (i : ι) (b : k[X]) (x : Branches k ι) :
    spike p i b * x = spike p i (b*x i) := by
  rw [spike,spike,← Pi.single_mul_left,mul_assoc]

theorem Proper.correct (h : Proper p A) (hx : Compatible p x) (i : ι) (hj : ∃ j, j ≠ i) :
    ∃ c, x - spike p i c ∈ A := by
  obtain ⟨j,hji⟩ := hj
  obtain ⟨y,hy,e⟩ := h.2 _ hx i
  have hd := dvd_sub (hx.dvd i j) ((h.1 _ hy).dvd i j)
  rw [e j hji,sub_sub_sub_cancel_right] at hd
  obtain ⟨c,hc⟩ := hd
  refine ⟨c,?_⟩
  have he : x - spike p i c = y := by
    funext l
    by_cases hl : l = i
    · subst l
      rw [Pi.sub_apply,spike,Pi.single_eq_same,← hc,sub_sub_cancel]
    · rw [Pi.sub_apply,spike,Pi.single_eq_of_ne hl,sub_zero,e l hl]
  rwa [he]

variable [Fintype ι]

omit [DecidableEq ι] in
theorem third (hn : 2 < Fintype.card ι) (i j : ι) : ∃ l, l ≠ i ∧ l ≠ j := by
  obtain ⟨a,b,c,hab,hac,hbc⟩ := Fintype.two_lt_card_iff.mp hn
  by_cases h : a ≠ i ∧ a ≠ j
  · exact ⟨a,h⟩
  by_cases h' : b ≠ i ∧ b ≠ j
  · exact ⟨b,h'⟩
  exact ⟨c,by grind⟩

omit [DecidableEq ι] in
theorem another (hn : 2 < Fintype.card ι) (i : ι) : ∃ j, j ≠ i := by
  obtain ⟨j,hj,_⟩ := third hn i i
  exact ⟨j,hj⟩

/-- A derivative on the common parameter and the weighted differences
of the branches, with values in k[X]/(g). -/
def defect (u : ι → AdjoinRoot g) (v : AdjoinRoot g) (f : k[X]) (z : Branches k ι) :=
  v * AdjoinRoot.mk g (derivative f) + ∑ i, u i * AdjoinRoot.mk g (z i)

/-- Equations for the parameters of the fibre. -/
def Parameters (p g : k[X]) (o : ι) (u : ι → AdjoinRoot g) (v : AdjoinRoot g) :=
  g.Monic ∧ g ∣ p ∧ u o = 1 ∧ (∀ i, IsUnit (u i)) ∧
    (∑ i, u i) = v * AdjoinRoot.mk g (derivative p)

variable {o : ι} {u : ι → AdjoinRoot g} {v : AdjoinRoot g}

omit [DecidableEq ι] in
theorem defect_add (u : ι → AdjoinRoot g) (v : AdjoinRoot g)
    (a b : k[X]) (x y : Branches k ι) :
    defect u v (a+b) (x+y) = defect u v a x + defect u v b y := by
  simp only [defect,map_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

omit [DecidableEq ι] in
theorem defect_sub (u : ι → AdjoinRoot g) (v : AdjoinRoot g)
    (a b : k[X]) (x y : Branches k ι) :
    defect u v (a-b) (x-y) = defect u v a x - defect u v b y := by
  simp only [defect,map_sub,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  exact sub_add_sub_comm _ _ _ _

theorem defect_spike (u : ι → AdjoinRoot g) (v : AdjoinRoot g) (i : ι) (b : k[X]) :
    defect u v 0 (Pi.single i b) = u i * AdjoinRoot.mk g b := by
  simp [defect,Pi.single_apply,apply_ite (AdjoinRoot.mk g),mul_ite]

omit [DecidableEq ι] in
theorem Parameters.independent (h : Parameters p g o u v) (hp : p ≠ 0)
    {a b : k[X]} (e : tuple p a x = tuple p b y) :
    defect u v a x = defect u v b y := by
  have ee (i : ι) : a - b = p * (y i - x i) := by
    have hi := congrFun e i
    simp only [tuple] at hi
    rw [mul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (hi.trans (add_comm _ _))
  let z := y o - x o
  have he : a - b = p * z := ee o
  have hx : x - y = fun _ => -z := by
    funext i
    have := mul_left_cancel₀ hp ((ee i).symm.trans he)
    rw [Pi.sub_apply,← this,neg_sub]
  apply sub_eq_zero.mp
  rw [← defect_sub,he,hx,defect,derivative_mul,map_add,map_mul,map_mul,
    AdjoinRoot.mk_eq_zero.mpr h.2.1,zero_mul,add_zero]
  simp only [map_neg,mul_neg,Finset.sum_neg_distrib,← Finset.sum_mul,h.2.2.2.2,mul_assoc,
    add_neg_cancel]

omit [DecidableEq ι] in
theorem Parameters.derivative_product (h : Parameters p g o u v)
    (a b : k[X]) (x y : Branches k ι) :
    defect u v (a*b) (fun i => a*y i + b*x i + p*(x i*y i)) =
      AdjoinRoot.mk g a * defect u v b y + AdjoinRoot.mk g b * defect u v a x := by
  have he (i : ι) : u i * AdjoinRoot.mk g (a*y i + b*x i + p*(x i*y i)) =
      AdjoinRoot.mk g a * (u i * AdjoinRoot.mk g (y i)) +
      AdjoinRoot.mk g b * (u i * AdjoinRoot.mk g (x i)) := by
    simp only [map_add,map_mul,AdjoinRoot.mk_eq_zero.mpr h.2.1,zero_mul,add_zero]
    ring
  rw [defect,defect,defect,derivative_mul,map_add,map_mul,map_mul]
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

/-- The subalgebra specified by a parameter. -/
def realization (h : Parameters p g o u v) : Subalgebra k (Branches k ι) where
  carrier := {w | ∃ f z, w = tuple p f z ∧ defect u v f z = 0}
  zero_mem' := ⟨0,0,by funext i; simp [tuple],by simp [defect]⟩
  one_mem' := ⟨1,0,by funext i; simp [tuple],by simp [defect]⟩
  add_mem' := by
    rintro _ _ ⟨a,x,rfl,hx⟩ ⟨b,y,rfl,hy⟩
    refine ⟨a+b,x+y,?_,by rw [defect_add,hx,hy,add_zero]⟩
    funext i
    simp only [tuple,Pi.add_apply]; ring
  mul_mem' := by
    rintro _ _ ⟨a,x,rfl,hx⟩ ⟨b,y,rfl,hy⟩
    refine ⟨a*b,fun i => a*y i + b*x i + p*(x i*y i),?_,?_⟩
    · funext i
      simp only [tuple,Pi.mul_apply]; ring
    · rw [h.derivative_product,hx,hy,mul_zero,mul_zero,add_zero]
  algebraMap_mem' := by
    intro c
    refine ⟨C c,0,?_,by simp [defect]⟩
    funext i
    change C c = _
    simp [tuple]

omit [DecidableEq ι] in
theorem mem_realization (h : Parameters p g o u v) (hp : p ≠ 0) (a : k[X]) (x : Branches k ι) :
    tuple p a x ∈ realization h ↔ defect u v a x = 0 := by
  refine ⟨?_, fun he => ⟨a,x,rfl,he⟩⟩
  rintro ⟨b,y,e,he⟩
  exact (h.independent hp e).trans he

theorem mem_spike (h : Parameters p g o u v) (hp : p ≠ 0) (i : ι) (b : k[X]) :
    spike p i b ∈ realization h ↔ g ∣ b := by
  rw [spike_eq,mem_realization h hp,defect_spike,← AdjoinRoot.mk_eq_zero]
  simpa only [mul_zero] using
    ((h.2.2.2.1 i).mul_right_inj (b := AdjoinRoot.mk g b) (c := 0))

theorem proper (h : Parameters p g o u v) : Proper p (realization h) := by
  constructor
  · rintro _ ⟨a,x,rfl,_⟩
    exact ⟨a,x,rfl⟩
  · rintro _ ⟨a,x,rfl⟩ i
    obtain ⟨w,hw⟩ := (h.2.2.2.1 i).exists_right_inv
    obtain ⟨b,hb⟩ := AdjoinRoot.mk_surjective (-(w * defect u v a x))
    refine ⟨tuple p a (x + Pi.single i b),⟨a,_,rfl,?_⟩,?_⟩
    · have hh := defect_add u v a 0 x (Pi.single i b)
      rw [add_zero,defect_spike,hb,mul_neg,← mul_assoc,hw,one_mul,add_neg_cancel] at hh
      exact hh
    · intro j hj
      simp [tuple,Pi.single_eq_of_ne hj]

omit [Fintype ι] in
theorem subtract (p a : k[X]) (x : Branches k ι) (i : ι) (c : k[X]) :
    tuple p a x - spike p i c = tuple p a (x - Pi.single i c) := by
  rw [spike_eq]
  funext j
  simp only [tuple,Pi.sub_apply]; ring

theorem correct_iff (h : Parameters p g o u v) (hp : p ≠ 0) (a : k[X]) (x : Branches k ι)
    (i : ι) (c : k[X]) :
    tuple p a x - spike p i c ∈ realization h ↔ defect u v a x = u i * AdjoinRoot.mk g c := by
  have he := defect_sub u v a 0 x (Pi.single i c)
  rw [sub_zero,defect_spike] at he
  rw [subtract,mem_realization h hp,he,sub_eq_zero]

/-- The divisor g is already determined by the allowable changes on
a single site. -/
theorem unique_divisor {b : k[X]} {w : ι → AdjoinRoot b} {s : AdjoinRoot b}
    (hp : p ≠ 0) (h : Parameters p g o u v) (h' : Parameters p b o w s)
    (he : realization h = realization h') : g = b := by
  have eq (r : k[X]) : g ∣ r ↔ b ∣ r := by
    rw [← mem_spike h hp o,← mem_spike h' hp o,he]
  apply eq_of_monic_of_associated h.1 h'.1
  apply Ideal.span_singleton_eq_span_singleton.mp
  ext r
  rw [Ideal.mem_span_singleton,Ideal.mem_span_singleton,eq]

/-- A correction at the reference site reads off the entire derivative. -/
theorem unique_parameters {w : ι → AdjoinRoot g} {s : AdjoinRoot g}
    (hp : p ≠ 0) (h : Parameters p g o u v) (h' : Parameters p g o w s)
    (he : realization h = realization h') : u = w ∧ v = s := by
  have e (a : k[X]) (x : Branches k ι) : defect u v a x = defect w s a x := by
    obtain ⟨r,hr⟩ := AdjoinRoot.mk_surjective (defect u v a x)
    have hx := (correct_iff h hp a x o r).mpr (by rw [h.2.2.1,one_mul,hr])
    rw [he,correct_iff h' hp,h'.2.2.1,one_mul,hr] at hx
    exact hx.symm
  constructor
  · funext i
    simpa only [defect_spike,map_one,mul_one] using e 0 (Pi.single i 1)
  · simpa [defect] using e X 0

end
end HTGeometry.ConstraintRelativity.Contact
