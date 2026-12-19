import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simultaneous interpolation on five moving points

The two coordinate functions on (0,0), (t,0), (2t,0), (3t,l t²), (0,t)
generate an algebra of polynomial responses. A Newton basis gives an exact
normal form. Varying the nonzero bend l leaves every proper restriction
and every leading coefficient space unchanged. The whole algebra still
detects the bend through a mixed divisibility condition.
-/
namespace HTGeometry.ConstraintRelativity.FivePoint

noncomputable section
open Polynomial

abbrev P := Polynomial ℚ
abbrev Values := Fin 5 → P

/-- First coordinate of the five sections. -/
def horizontal (t : P) : Values := ![0,t,2*t,3*t,0]

/-- Only the fourth section bends away from the horizontal axis. -/
def vertical (t l : P) : Values := ![0,0,0,l*t^2,t]

/-- Responses of a single polynomial formula on all five sections. -/
def responses (t l : P) : Subalgebra P Values :=
  Algebra.adjoin P {horizontal t, vertical t l}

/-- Coefficients in the basis 1, X, Y, X(X-t)/2, X(X-t)(X-2t)/6. -/
def table (t l a x y z w : P) : Values :=
  ![a, a+t*x, a+2*t*x+t^2*z, a+3*t*x+3*t^2*z+l*t^2*y+t^3*w, a+t*y]

private def inForm (t l : P) (v : Values) : Prop :=
  ∃ a x y z w, v = table t l a x y z w

private theorem inForm_add {t l : P} {u v : Values} (hu : inForm t l u)
    (hv : inForm t l v) : inForm t l (u + v) := by
  obtain ⟨a,x,y,z,w,rfl⟩ := hu
  obtain ⟨b,p,q,r,s,rfl⟩ := hv
  refine ⟨a+b,x+p,y+q,z+r,w+s,?_⟩
  funext i
  fin_cases i <;> simp [table] <;> ring

private theorem inForm_smul {t l : P} (c : P) {v : Values} (hv : inForm t l v) :
    inForm t l (c • v) := by
  obtain ⟨a,x,y,z,w,rfl⟩ := hv
  refine ⟨c*a,c*x,c*y,c*z,c*w,?_⟩
  funext i
  fin_cases i <;> simp [table] <;> ring

private theorem inForm_horizontal {t l : P} {v : Values} (hv : inForm t l v) :
    inForm t l (horizontal t * v) := by
  obtain ⟨a,x,y,z,w,rfl⟩ := hv
  refine ⟨0,a+t*x,0,2*x+2*t*z,3*z+3*l*y+3*t*w,?_⟩
  funext i
  fin_cases i <;> simp [table, horizontal] <;> ring

private theorem inForm_vertical {t l : P} {v : Values} (hv : inForm t l v) :
    inForm t l (vertical t l * v) := by
  obtain ⟨a,x,y,z,w,rfl⟩ := hv
  refine ⟨0,0,a+t*y,0,l*(3*x-y+t*(3*z+l*y)+t^2*w),?_⟩
  funext i
  fin_cases i <;> simp [table, vertical]
  ring

/-- Induct on the formula as a multiplier of the space of Newton tables. -/
private theorem inForm_of_mem {t l : P} {v : Values} (hv : v ∈ responses t l) :
    inForm t l v := by
  have stable : ∀ u, inForm t l u → inForm t l (v*u) := by
    change v ∈ Algebra.adjoin P {horizontal t, vertical t l} at hv
    induction hv using Algebra.adjoin_induction with
    | mem g hg =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · exact fun _ => inForm_horizontal
      · exact fun _ => inForm_vertical
    | algebraMap c =>
      intro u hu
      rw [← Algebra.smul_def]
      exact inForm_smul c hu
    | add p q _ _ hp hq =>
      intro u hu
      rw [add_mul]
      exact inForm_add (hp u hu) (hq u hu)
    | mul p q _ _ hp hq =>
      intro u hu
      rw [mul_assoc]
      exact hp _ (hq u hu)
  have h1 : inForm t l 1 := by
    refine ⟨1,0,0,0,0,?_⟩
    funext i
    fin_cases i <;> simp [table]
  simpa only [mul_one] using stable 1 h1

private def half : P := C (1/2:ℚ)
private def third : P := C (1/3:ℚ)

private theorem half_spec : 2 * half = 1 := by
  change 2 * C (1/2:ℚ) = 1
  rw [← map_ofNat (C : ℚ →+* P) 2, ← map_mul]
  norm_num

private theorem third_spec : 3 * third = 1 := by
  change 3 * C (1/3:ℚ) = 1
  rw [← map_ofNat (C : ℚ →+* P) 3, ← map_mul]
  norm_num

theorem horizontal_mem (t l : P) : horizontal t ∈ responses t l := by
  unfold responses
  apply Algebra.subset_adjoin
  simp

theorem vertical_mem (t l : P) : vertical t l ∈ responses t l := by
  unfold responses
  apply Algebra.subset_adjoin
  simp

private def second (t : P) : Values := ![0,0,t^2,3*t^2,0]
private def last (t : P) : Values := ![0,0,0,t^3,0]

private theorem second_mem {A : Subalgebra P Values} {t : P} (hx : horizontal t ∈ A) :
    second t ∈ A := by
  have h : second t = half • (horizontal t * horizontal t - t • horizontal t) := by
    funext i
    fin_cases i <;> simp [second, horizontal]
    · linear_combination -t^2 * half_spec
    · linear_combination -3*t^2 * half_spec
  rw [h]
  exact A.smul_mem (sub_mem (mul_mem hx hx) (A.smul_mem hx t)) _

private theorem last_mem {A : Subalgebra P Values} {t : P} (hx : horizontal t ∈ A) :
    last t ∈ A := by
  have h : last t = third • (horizontal t * second t - (2*t) • second t) := by
    funext i
    fin_cases i <;> simp [last, horizontal, second]
    linear_combination -t^3 * third_spec
  rw [h]
  exact A.smul_mem (sub_mem (mul_mem hx (second_mem hx)) (A.smul_mem (second_mem hx) (2*t))) _

theorem table_mem (t l a x y z w : P) : table t l a x y z w ∈ responses t l := by
  have h : table t l a x y z w =
      a • (1 : Values) + x • horizontal t + y • vertical t l + z • second t + w • last t := by
    funext i
    fin_cases i <;> simp [table, horizontal, vertical, second, last] <;> ring
  rw [h]
  exact add_mem (add_mem (add_mem (add_mem ((responses t l).smul_mem (one_mem _) _)
    ((responses t l).smul_mem (horizontal_mem t l) _))
    ((responses t l).smul_mem (vertical_mem t l) _))
    ((responses t l).smul_mem (second_mem (horizontal_mem t l)) _))
    ((responses t l).smul_mem (last_mem (horizontal_mem t l)) _)

theorem mem_iff_table {t l : P} {v : Values} :
    v ∈ responses t l ↔ ∃ a x y z w, v = table t l a x y z w := by
  refine ⟨inForm_of_mem, ?_⟩
  rintro ⟨a,x,y,z,w,rfl⟩
  exact table_mem t l a x y z w

/-- The first two horizontal differences and the vertical difference have
their usual divisors. The third horizontal difference is coupled to the fifth
section, and the corrected difference is divisible by t³. -/
theorem mem_iff_differences {t l : P} {v : Values} :
    v ∈ responses t l ↔
    t ∣ v 1 - v 0 ∧ t ∣ v 4 - v 0 ∧ t^2 ∣ v 2 - 2*v 1 + v 0 ∧
    t^3 ∣ (v 3 - 3*v 2 + 3*v 1 - v 0) - l*t*(v 4-v 0) := by
  constructor
  · intro hv
    obtain ⟨a,x,y,z,w,rfl⟩ := inForm_of_mem hv
    exact ⟨⟨x,by simp [table]⟩, ⟨y,by simp [table]⟩, ⟨z,by simp [table]; ring⟩,
      ⟨w,by simp [table]; ring⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,⟨w,hw⟩⟩
    apply mem_iff_table.mpr
    refine ⟨v 0,x,y,z,w,?_⟩
    funext i
    fin_cases i <;> simp [table]
    · linear_combination hx
    · linear_combination 2*hx + hz
    · linear_combination 3*hx + l*t*hy + 3*hz + hw
    · linear_combination hy

/-- The response algebras for two constant bends distinguish the bend exactly. -/
theorem vertical_mem_iff (l m : ℚ) :
    vertical X (C m) ∈ responses X (C l) ↔ m = l := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := (mem_iff_differences.mp h).2.2.2
    have eq : C m - C l = X * p := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ℚ)))
      simp [vertical] at hp
      linear_combination hp
    simpa [sub_eq_zero] using congrArg (eval (0:ℚ)) eq
  · rintro rfl
    exact vertical_mem _ _

/-- A single factor of t clears the obstruction for any target bend. -/
theorem scale_vertical_mem (t l m : P) : t • vertical t m ∈ responses t l := by
  apply mem_iff_table.mpr
  refine ⟨0,0,t,0,m-l,?_⟩
  funext i
  fin_cases i <;> simp [table, vertical]
  ring

/-- All extensions of the responses on S. Outside S the values are unconstrained. -/
def restrictions (A : Subalgebra P Values) (S : Set (Fin 5)) : Set Values :=
  {v | ∃ f ∈ A, Set.EqOn f v S}

/-- The restriction of the polynomial responses to the sites S. -/
abbrev onSites (t l : P) (S : Set (Fin 5)) := restrictions (responses t l) S

private theorem vertical_except (t : P) {l : ℚ} (hl : l ≠ 0) (m : ℚ) (i : Fin 5) :
    ∃ f ∈ responses t (C l), ∀ j, j ≠ i → f j = vertical t (C m) j := by
  let d := C m - C l
  fin_cases i
  · refine ⟨_,table_mem t (C l) (t^2*d) (-t*d) (1-t*d) d (C l*d),?_⟩
    intro j
    fin_cases j <;> simp [table,vertical,d] <;> ring
  · refine ⟨_,table_mem t (C l) 0 (-t*d*third) 1 (2*d*third) 0,?_⟩
    intro j
    fin_cases j <;> simp [table,vertical,d]
    · ring
    · linear_combination t^2 * (C m - C l) * third_spec
  · refine ⟨_,table_mem t (C l) 0 0 1 (d*third) 0,?_⟩
    intro j
    fin_cases j <;> simp [table,vertical,d]
    linear_combination t^2 * (C m - C l) * third_spec
  · refine ⟨_, vertical_mem t (C l), ?_⟩
    intro j
    fin_cases j <;> simp [vertical]
  · refine ⟨_, table_mem t (C l) 0 0 (C (m/l)) 0 0, ?_⟩
    intro j
    fin_cases j <;> simp [table,vertical]
    have h : C (m/l) * C l = C m := by rw [← C_mul, div_mul_cancel₀ _ hl]
    linear_combination t^2 * h

private theorem onSites_subset (t : P) {l : ℚ} (hl : l ≠ 0) (m : ℚ) {S : Set (Fin 5)}
    (hS : S ≠ Set.univ) : onSites t (C m) S ⊆ onSites t (C l) S := by
  obtain ⟨i,hi⟩ := (Set.ne_univ_iff_exists_notMem S).mp hS
  obtain ⟨g,hg,eg⟩ := vertical_except t hl m i
  rintro v ⟨f,hf,ef⟩
  obtain ⟨a,x,y,z,w,rfl⟩ := inForm_of_mem hf
  refine ⟨_,add_mem (table_mem t (C l) a x 0 z w)
    ((responses t (C l)).smul_mem hg y),?_⟩
  intro j hj
  have hji : j ≠ i := fun e => hi (e ▸ hj)
  rw [← ef hj, Pi.add_apply, Pi.smul_apply, eg j hji]
  fin_cases j <;> simp [table,vertical] <;> ring

/-- Every proper restriction of the full polynomial images agrees. -/
theorem onSites_eq (t : P) {l m : ℚ} (hl : l ≠ 0) (hm : m ≠ 0) {S : Set (Fin 5)}
    (hS : S ≠ Set.univ) : onSites t (C l) S = onSites t (C m) S :=
  Set.Subset.antisymm (onSites_subset t hm l hS) (onSites_subset t hl m hS)

/-- Degree n leading vectors for the filtration induced by the ambient t-adic order.
The lower coefficients must vanish on all sites together. -/
def leading (t l : P) (n : ℕ) : Set (Fin 5 → ℚ) :=
  {v | ∃ f ∈ responses t l, ∀ i, ∃ q : P, f i = t^n * (C (v i) + t*q)}

private theorem vec_away {M : Type*} {i : Fin 5} (hi : i ≠ 3) (a b c d e u : M) :
    ![a,b,c,d,e] i = ![a,b,c,u,e] i := by
  fin_cases i <;> simp at hi ⊢

private theorem table_away {i : Fin 5} (hi : i ≠ 3) (t l m a x y z w : P) :
    table t m a x y z w i = table t l a x y z w i :=
  vec_away hi a (a+t*x) (a+2*t*x+t^2*z) (a+3*t*x+3*t^2*z+m*t^2*y+t^3*w)
    (a+t*y) (a+3*t*x+3*t^2*z+l*t^2*y+t^3*w)

private theorem change_bend (t l m a x y z w D u v : P)
    (hd : t*y = D*u)
    (hv : a+3*t*x+3*t^2*z+l*t^2*y+t^3*w = D*v) :
    a+3*t*x+3*t^2*z+m*t^2*y+t^3*w = D*(v+t*((m-l)*u)) := by
  linear_combination hv + (m-l)*t*hd

private theorem leading_subset (t l m : P) (n : ℕ) : leading t l n ⊆ leading t m n := by
  rintro v ⟨f,hf,e⟩
  obtain ⟨a,x,y,z,w,rfl⟩ := inForm_of_mem hf
  refine ⟨_,table_mem t m a x y z w,?_⟩
  intro i
  obtain ⟨q,hq⟩ := e i
  by_cases hi : i = 3
  · subst i
    obtain ⟨q₀,h₀⟩ := e 0
    obtain ⟨q₄,h₄⟩ := e 4
    refine ⟨q + (m-l) * ((C (v 4) + t*q₄) - (C (v 0) + t*q₀)),?_⟩
    have hd : t*y = t^n * ((C (v 4) + t*q₄) - (C (v 0) + t*q₀)) := by
      rw [mul_sub, ← h₀, ← h₄]
      simp [table]
    rw [mul_add t, ← add_assoc]
    exact change_bend t l m a x y z w _ _ _ hd hq
  · exact ⟨q,(table_away hi t l m a x y z w).trans hq⟩

/-- Even the labelled leading subspaces coincide, including every degree. -/
theorem leading_eq (t l m : P) (n : ℕ) : leading t l n = leading t m n :=
  Set.Subset.antisymm (leading_subset t l m n) (leading_subset t m l n)

/-- A single fixed response separates the two algebras with bends 1 and 2.
The discrepancy disappears after multiplication by X. -/
theorem five_point_separation :
    (∀ S : Set (Fin 5), S ≠ Set.univ → onSites X 1 S = onSites X 2 S) ∧
    (∀ n, leading X 1 n = leading X 2 n) ∧
    vertical X 1 ∈ responses X 1 ∧ vertical X 1 ∉ responses X 2 ∧
    (X : P) • vertical X 1 ∈ responses X 2 := by
  refine ⟨?_, leading_eq X 1 2, vertical_mem _ _, ?_, scale_vertical_mem _ _ _⟩
  · intro S hS
    simpa only [C_1, map_ofNat] using onSites_eq X (l := 1) (m := 2) (by norm_num) (by norm_num) hS
  · simpa only [C_1, map_ofNat] using (vertical_mem_iff 2 1).not.mpr (by norm_num)

/-- The common observations on all proper sets of sites, with no choice of a
common polynomial across sets. -/
def sameProperImages (A : Subalgebra P Values) : Prop :=
  ∀ S : Set (Fin 5), S ≠ Set.univ → restrictions A S = onSites X 1 S

/-- This isolated second-order change would make every bend admissible. -/
def spike : Values := ![0,0,0,X^2,0]

private def diff (v : Values) : P := v 3 - 3*v 2 + 3*v 1 - v 0

/-- What remains of the four divisibility conditions under proper restriction. -/
def compatible (v : Values) : Prop :=
  X ∣ v 1-v 0 ∧ X ∣ v 4-v 0 ∧ X^2 ∣ v 2-2*v 1+v 0 ∧ X^2 ∣ diff v

private theorem except_proper (i : Fin 5) : {j | j ≠ i} ≠ Set.univ :=
  (Set.ne_univ_iff_exists_notMem _).mpr ⟨i, fun h => h rfl⟩

private theorem copy_except {A B : Subalgebra P Values}
    (h : ∀ S, S ≠ Set.univ → restrictions A S = restrictions B S) (i : Fin 5)
    {v : Values} (hv : v ∈ A) : ∃ f ∈ B, ∀ j, j ≠ i → f j = v j := by
  have h0 : v ∈ restrictions A {j | j ≠ i} := ⟨v,hv,fun _ _ => rfl⟩
  rw [h _ (except_proper i)] at h0
  obtain ⟨f,hf,e⟩ := h0
  exact ⟨f,hf,fun _ hj => e hj⟩

private theorem compatible_of_mem {A : Subalgebra P Values} (hA : sameProperImages A)
    {v : Values} (hv : v ∈ A) : compatible v := by
  obtain ⟨f,hf,ef⟩ := copy_except (B := responses X 1) hA 3 hv
  obtain ⟨g,hg,eg⟩ := copy_except (B := responses X 1) hA 4 hv
  obtain ⟨h₁,h₂,h₃,_⟩ := mem_iff_differences.mp hf
  rw [ef 1 (by decide),ef 0 (by decide)] at h₁
  rw [ef 4 (by decide),ef 0 (by decide)] at h₂
  rw [ef 2 (by decide),ef 1 (by decide),ef 0 (by decide)] at h₃
  refine ⟨h₁,h₂,h₃,?_⟩
  unfold diff
  rw [← eg 3 (by decide),← eg 2 (by decide),← eg 1 (by decide),← eg 0 (by decide)]
  obtain ⟨a,x,y,z,w,rfl⟩ := inForm_of_mem hg
  refine ⟨y+X*w,?_⟩
  simp [table]
  ring

private theorem generated_le {A : Subalgebra P Values} {l : P}
    (hx : horizontal X ∈ A) (hy : vertical X l ∈ A) : responses X l ≤ A := by
  apply Algebra.adjoin_le
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl
  · exact hx
  · exact hy

/-- A common lift on the sites other than 3 fixes a scalar bend modulo X. -/
private theorem contains_bend {A : Subalgebra P Values} (hx : horizontal X ∈ A)
    (hA : sameProperImages A) : ∃ l : ℚ, responses X (C l) ≤ A := by
  obtain ⟨g,hg,eg⟩ := copy_except (A := responses X 1) (B := A)
    (fun S hS => (hA S hS).symm) 3 (vertical_mem X 1)
  obtain ⟨p,hp⟩ := (compatible_of_mem hA hg).2.2.2
  unfold diff at hp
  rw [eg 0 (by decide),eg 1 (by decide),eg 2 (by decide)] at hp
  simp [vertical] at hp
  obtain ⟨q,hq⟩ := X_dvd_sub_C (p := p)
  refine ⟨p.coeff 0,generated_le hx ?_⟩
  have he : vertical X (C (p.coeff 0)) = g - q • last X := by
    funext j
    by_cases hj : j = 3
    · subst j
      simp [vertical,last,hp]
      linear_combination -(X:P)^2*hq
    · rw [Pi.sub_apply, Pi.smul_apply, eg j hj]
      fin_cases j <;> simp [vertical,last] at hj ⊢
  rw [he]
  exact sub_mem hg (A.smul_mem (last_mem hx) q)

/-- For any fixed bend, one scalar multiple of the isolated change suffices
to realize every compatible vector. -/
private theorem subtract_spike {v : Values} (hv : compatible v) (l : P) :
    ∃ p : P, v - p • spike ∈ responses X l := by
  obtain ⟨h₁,h₂,h₃,⟨q,hq⟩⟩ := hv
  obtain ⟨r,hr⟩ := h₂
  refine ⟨q-l*r, mem_iff_differences.mpr ?_⟩
  simp [spike]
  refine ⟨h₁,⟨r,hr⟩,h₃,0,?_⟩
  unfold diff at hq
  linear_combination hq - l*X*hr

private theorem spike_mul_mem (l : P) : (X:P) • spike ∈ responses X l := by
  have he : (X:P) • spike = last X := by
    funext i
    fin_cases i <;> simp [spike,last]
    ring
  rw [he]
  exact last_mem (horizontal_mem X l)

/-- If two lifts differ by a multiple of the isolated change, this multiple
is already in the smaller algebra unless the full spike is present. -/
private theorem reduce_spike {A : Subalgebra P Values} {l p : P}
    (h : responses X l ≤ A) (hsp : spike ∉ A) (hp : p • spike ∈ A) :
    p • spike ∈ responses X l := by
  obtain ⟨q,hq⟩ := X_dvd_sub_C (p := p)
  have hq' : (p - C (p.coeff 0)) • spike ∈ responses X l := by
    rw [hq, mul_comm, mul_smul]
    exact (responses X l).smul_mem (spike_mul_mem l) q
  by_cases he : p.coeff 0 = 0
  · simpa only [he,C_0,sub_zero] using hq'
  have hc := sub_mem hp (h hq')
  rw [sub_smul, sub_sub_cancel] at hc
  have hi := A.smul_mem hc (C (p.coeff 0)⁻¹)
  rw [← mul_smul, ← C_mul, inv_mul_cancel₀ he, C_1, one_smul] at hi
  exact (hsp hi).elim

private theorem bend_ne_zero {l : ℚ} (hl : sameProperImages (responses X (C l))) :
    l ≠ 0 := by
  intro he
  subst l
  obtain ⟨g,hg,eg⟩ := copy_except (A := responses X 1) (B := responses X (C 0))
    (fun S hS => (hl S hS).symm) 4 (vertical_mem X 1)
  obtain ⟨p,hp⟩ := (mem_iff_differences.mp hg).2.2.2
  rw [eg 0 (by decide),eg 1 (by decide),eg 2 (by decide),eg 3 (by decide)] at hp
  simp [vertical] at hp
  have h : (1:P) = X*p := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ℚ)))
    linear_combination hp
  have hh := congrArg (eval (0:ℚ)) h
  simp at hh

/-- Classification with a marked horizontal coordinate. Among all subalgebras
with the same proper images, either every compatible vector occurs, or there
is a unique nonzero rational bend. -/
theorem classify (A : Subalgebra P Values) (hx : horizontal X ∈ A)
    (hA : sameProperImages A) :
    (∀ v : Values, v ∈ A ↔ compatible v) ∨
    ∃! l : ℚ, l ≠ 0 ∧ A = responses X (C l) := by
  obtain ⟨l,hl⟩ := contains_bend hx hA
  by_cases hs : spike ∈ A
  · left
    intro v
    refine ⟨compatible_of_mem hA,fun hv => ?_⟩
    obtain ⟨p,hp⟩ := subtract_spike hv (C l)
    simpa only [sub_add_cancel] using add_mem (hl hp) (A.smul_mem hs p)
  · right
    have he : A = responses X (C l) := by
      refine le_antisymm ?_ hl
      intro v hv
      obtain ⟨p,hp⟩ := subtract_spike (compatible_of_mem hA hv) (C l)
      have hd := sub_mem hv (hl hp)
      rw [sub_sub_cancel] at hd
      simpa only [sub_add_cancel] using add_mem hp (reduce_spike hl hs hd)
    subst A
    refine ⟨l,⟨bend_ne_zero hA,rfl⟩,?_⟩
    rintro m ⟨_,hm⟩
    exact (vertical_mem_iff l m).mp (hm.symm ▸ vertical_mem X (C m))

end
end HTGeometry.ConstraintRelativity.FivePoint
