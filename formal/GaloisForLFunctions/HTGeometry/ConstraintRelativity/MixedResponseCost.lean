import GaloisForLFunctions.HTGeometry.ConstraintRelativity.MixedResponse
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The price of a mixed response on a collapsing cube

The squarefree coefficients and the values on the vertices ±t are two
bases of the same algebra when t ≠ 0. Multiplication is diagonal in the
value basis. In the coefficient basis each coordinate has square t².
For the target t times the full product, the least sum of squared input
coefficients for the d coordinate squares and one extra control t² is
1/((d+1)t²). The least sum at a single vertex is t^(2(d-1))/(d+1) for d ≥ 1.
-/

namespace HTGeometry.ConstraintRelativity.MixedResponse
open Module
noncomputable section

variable {d : ℕ}

/-- The two evaluations of the new coordinate. -/
def signed (t : ℝ) (b : Bool) : ℝ := if b then t else -t

private def row (b : Bool) (a : State ℝ (d+1)) : State ℝ d :=
  fun y => a (Fin.cons b y)

/-- Evaluate a squarefree polynomial at a vertex of the cube. -/
def values (t : ℝ) : {d : ℕ} → State ℝ d → State ℝ d
  | 0, a, x => a x
  | n+1, a, x => values (d := n) t (row false a) (Fin.tail x) +
      signed t (x 0) * values (d := n) t (row true a) (Fin.tail x)

private theorem values_step (t : ℝ) (a : State ℝ (d+1)) (x : Fin (d+1) → Bool) :
    values t a x = values t (row false a) (Fin.tail x) +
      signed t (x 0) * values t (row true a) (Fin.tail x) := rfl

private theorem values_cons (t : ℝ) (a : State ℝ (d+1)) (b : Bool) (x : Fin d → Bool) :
    values t a (Fin.cons b x) =
      values t (row false a) x + signed t b * values t (row true a) x := by
  rw [values,Fin.cons_zero,Fin.tail_cons]

private theorem values_add (t : ℝ) (a c : State ℝ d) :
    values t (a+c) = values t a + values t c := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have e (b : Bool) : row b (a+c) = row b a + row b c := rfl
    funext x
    rw [Pi.add_apply,values,values_step t a,values_step t c,e,e,ih,ih]
    simp only [Pi.add_apply]
    ring

private theorem values_smul (t c : ℝ) (a : State ℝ d) :
    values t (c • a) = c • values t a := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have e (b : Bool) : row b (c • a) = c • row b a := rfl
    funext x
    rw [Pi.smul_apply,values,values_step t a,e,e,ih,ih]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

def evaluation (t : ℝ) : Module.End ℝ (State ℝ d) where
  toFun := values t
  map_add' := values_add t
  map_smul' c a := values_smul t c a

private theorem values_injective {t : ℝ} (ht : t ≠ 0) (d : ℕ) :
    Function.Injective (values (d := d) t) := by
  induction d with
  | zero => exact fun _ _ h => h
  | succ d ih =>
    intro a c h
    have rows (x : Fin d → Bool) :
        values t (row false a) x = values t (row false c) x ∧
        values t (row true a) x = values t (row true c) x := by
      have hp := congrFun h (Fin.cons true x)
      have hn := congrFun h (Fin.cons false x)
      simp [values_cons,signed] at hp hn
      constructor
      · linear_combination (hp + hn) / 2
      · apply mul_left_cancel₀ ht
        linear_combination (hp - hn) / 2
    have hn := ih (a₁ := row false a) (a₂ := row false c) (funext fun x => (rows x).1)
    have hp := ih (a₁ := row true a) (a₂ := row true c) (funext fun x => (rows x).2)
    funext x
    rw [← Fin.cons_self_tail x]
    cases x 0 with
    | false => exact congrFun hn _
    | true => exact congrFun hp _

/-- For nonzero t the moment coordinates and the ordinary value coordinates
are related by an invertible linear map. -/
theorem evaluation_bijective {t : ℝ} (ht : t ≠ 0) (d : ℕ) :
    Function.Bijective (evaluation (d := d) t) := by
  have h : Function.Injective (evaluation (d := d) t) := values_injective ht d
  exact ⟨h,LinearMap.injective_iff_surjective.mp h⟩

private theorem row_zero (t : ℝ) (a : State ℝ (d+1)) (b : Bool) :
    row b (shift (t^2) 0 a) =
      if b then row false a else (t^2) • row true a := by
  funext y
  have e (c : Bool) : Function.update (Fin.cons (α := fun _ : Fin (d+1) => Bool) b y)
      0 c = Fin.cons c y := by
    funext i
    cases i using Fin.cases <;> simp
  cases b <;> simp [row,shift,e]

private theorem row_succ (t : ℝ) (a : State ℝ (d+1)) (b : Bool) (i : Fin d) :
    row b (shift (t^2) i.succ a) = shift (t^2) i (row b a) := by
  funext y
  simp [row,shift]

/-- The commuting operators are simultaneous evaluations at ordinary
separated points for each nonzero t. -/
theorem evaluation_shift (t : ℝ) (i : Fin d) (a : State ℝ d) (x : Fin d → Bool) :
    values t (shift (t^2) i a) x = signed t (x i) * values t a x := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    rw [values,values_step t a]
    cases i using Fin.cases with
    | zero =>
      rw [row_zero,row_zero]
      cases h : x 0 <;> simp [signed,values_smul] <;> ring
    | succ i =>
      rw [row_succ,row_succ,ih,ih]
      change _ + signed t (x 0) * _ = signed t (Fin.tail x i) * _
      ring

/-- d local square operations and one common scalar square. -/
def synthesis (t : ℝ) (a : Fin (d+1) → State ℝ d) : State ℝ d :=
  t^2 • a 0 + squares (shift (t^2)) (fun i => a i.succ)

/-- Target obtained by multiplying the vacuum by all the coordinates and t. -/
def target (d : ℕ) (t : ℝ) : State ℝ d :=
  t • mixed (shift (t^2)) (atom (fun _ => false))

theorem synthesis_apply (t : ℝ) (a : Fin (d+1) → State ℝ d) (x : Fin d → Bool) :
    synthesis t a x = t^2 * ∑ i, a i x := by
  rw [Fin.sum_univ_succ]
  simp [synthesis,squares,shift_square,Finset.sum_apply,Finset.mul_sum,mul_add]

theorem target_apply (t : ℝ) (x : Fin d → Bool) :
    target d t x = if x = (fun _ => true) then t else 0 := by
  simp [target,mixed_atom,atom,mul_ite]

/-- Squared coefficient norm of all the inputs. -/
def inputCost (a : Fin (d+1) → State ℝ d) : ℝ := ∑ i, ∑ x, (a i x)^2

private theorem sum_bound (a : Fin (d+1) → ℝ) :
    (∑ i, a i)^2 ≤ (↑d+1:ℝ) * ∑ i, a i^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (d+1)))
    (fun _ => (1:ℝ)) a

private theorem cost_bound {t : ℝ} (ht : t ≠ 0) (a : Fin (d+1) → State ℝ d)
    (ha : synthesis t a = target d t) : 1 / ((↑d+1:ℝ)*t^2) ≤ inputCost a := by
  let x : Fin d → Bool := fun _ => true
  have h := congrFun ha x
  rw [synthesis_apply,target_apply,if_pos rfl] at h
  have e : (∑ i, a i x) = 1/t := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    rw [h]
    field_simp
  have hb := sum_bound (d := d) fun i => a i x
  rw [e] at hb
  have hl : ∑ i, (a i x)^2 ≤ inputCost a :=
    Finset.sum_le_sum fun i _ => Finset.single_le_sum
      (f := fun y => (a i y)^2) (fun y _ => sq_nonneg _) (Finset.mem_univ x)
  apply le_trans _ hl
  rw [mul_comm (↑d+1:ℝ), ← div_div, div_le_iff₀ (by positivity)]
  simpa [div_pow,mul_comm] using hb

private def equalInputs (d : ℕ) (t : ℝ) : Fin (d+1) → State ℝ d :=
  fun _ x => if x = (fun _ => true) then 1 / ((↑d+1:ℝ)*t) else 0

/-- Exact price for the whole response at every nonzero separation. -/
theorem minimum_cost {t : ℝ} (ht : t ≠ 0) (d : ℕ) :
    IsLeast {r | ∃ a : Fin (d+1) → State ℝ d, synthesis t a = target d t ∧
      inputCost a = r} (1 / ((↑d+1:ℝ)*t^2)) := by
  constructor
  · refine ⟨equalInputs d t,?_,?_⟩
    · funext x
      rw [synthesis_apply,target_apply]
      by_cases h : x = (fun _ => true)
      · simp [equalInputs,h]
        field_simp
      · simp [equalInputs,h]
    · simp [inputCost,equalInputs,ite_pow]
      field_simp
  · rintro _ ⟨a,ha,rfl⟩
    exact cost_bound ht a ha


private theorem row_top (b : Bool) :
    row (d := d) b (atom (fun _ => true)) = if b then atom (fun _ => true) else 0 := by
  have e : (fun _ : Fin (d+1) => true) =
      Fin.cons true (fun _ : Fin d => true) := (Fin.cons_self_tail _).symm
  funext x
  cases b <;> simp [row,atom,e,Fin.cons_inj]

private theorem values_top (t : ℝ) (x : Fin d → Bool) :
    values t (atom (fun _ => true)) x = ∏ i, signed t (x i) := by
  induction d with
  | zero =>
    have h : x = fun _ => true := by
      funext i
      exact Fin.elim0 i
    simp [values,atom,h]
  | succ d ih =>
    have h : values (d := d) t 0 = 0 := map_zero (evaluation t)
    rw [values_step,row_top,row_top, Fin.prod_univ_succ]
    simp only [Bool.false_eq_true, ↓reduceIte, h, Pi.zero_apply, zero_add,ih]
    rfl

theorem target_values (t : ℝ) (x : Fin d → Bool) :
    values t (target d t) x = t * ∏ i, signed t (x i) := by
  rw [target, mixed_atom,values_smul,Pi.smul_apply,smul_eq_mul,values_top]

private theorem scalar_minimum (c : ℝ) (d : ℕ) :
    IsLeast {r | ∃ a : Fin (d+1) → ℝ, (∑ i, a i) = c ∧ (∑ i, a i^2) = r}
      (c^2/(↑d+1:ℝ)) := by
  constructor
  · refine ⟨fun _ => c / (↑d+1:ℝ),?_,?_⟩
    · simp
      field_simp
    · simp
      field_simp
  · rintro _ ⟨a,ha,rfl⟩
    rw [div_le_iff₀ (by positivity),← ha,mul_comm]
    exact sum_bound a

/-- Scalar measurements at each separate vertex have a bounded price,
including the one-dimensional case. -/
theorem vertex_minimum {t : ℝ} (ht : t ≠ 0) (x : Fin (d+1) → Bool) :
    IsLeast {r | ∃ a : Fin (d+1+1) → ℝ, t^2 * (∑ i, a i) = values t (target (d+1) t) x ∧
      (∑ i, a i^2) = r} ((t^d)^2 / (↑(d+1)+1:ℝ)) := by
  have hq : (values t (target (d+1) t) x / t^2)^2 = (t^d)^2 := by
    have h (i : Fin (d+1)) : signed t (x i) ^ 2 = t^2 := by
      cases hx : x i <;> simp [signed]
    rw [target_values,div_pow,mul_pow, ← Finset.prod_pow]
    simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_succ _ d]
    field_simp
    ring
  have he (a : Fin (d+1+1) → ℝ) :
      t^2 * (∑ i, a i) = values t (target (d+1) t) x ↔
      (∑ i, a i) = values t (target (d+1) t) x / t^2 := by
    rw [eq_div_iff (pow_ne_zero 2 ht),mul_comm]
  simp only [he, ← hq]
  exact scalar_minimum _ _

end
end HTGeometry.ConstraintRelativity.MixedResponse
