import GaloisForLFunctions.HTGeometry.UniformObservations.ExchangeCone

/-!
# Aggregating amplitudes and pulling back probes

A map of sites sends an amplitude to the sum over each fibre. A probe
travels the other way by precomposition. Reindexing by the exchange
turns the measured response into a quadratic form on the original
sites, even when many have the same image.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Shared.Transfer

open Quadratic

variable {E F : Type*} [Fintype E]

def push (f : E → F) (x : E → ℂ) (a : F) := ∑ i, if f i = a then x i else 0

def evaluate (w : E → E → ℂ) (x : E → ℂ) := ∑ i, ∑ j, x i * (x j * w i j)

def test (y : F → ℂ) (a b c : F) : ℂ := if b = a then conj (y c) else 0

theorem push_id (x : E → ℂ) : push id x = x := by
  funext a
  rw [push,sum_eq_single_of_mem a (mem_univ _)]
  · simp
  exact fun _ _ n => if_neg n

theorem push_scale (f : E → F) (x : E → ℂ) (c : ℂ) :
    push f (c • x) = c • push f x := by
  funext a
  simp only [push,Pi.smul_apply,smul_eq_mul,mul_ite,mul_zero,Finset.mul_sum]

theorem support (f : E → F) (S : Set E) :
    {a | push f (indicator S) a ≠ 0} = f '' S := by
  ext a
  have e : push f (indicator S) a = ((univ.filter (fun i => f i = a ∧ i ∈ S)).card : ℂ) := by
    simp only [push,indicator,← ite_and,sum_boole]
  rw [Set.mem_setOf_eq,e,Nat.cast_ne_zero,← Nat.pos_iff_ne_zero,card_pos,Finset.Nonempty,
    Set.mem_image]
  simp only [mem_filter,mem_univ,true_and,and_comm]

omit [Fintype E] in
theorem test_site (a b c d : F) : test (indicator {d}) a b c =
    if b = a ∧ c = d then 1 else 0 := by
  by_cases u : b = a <;> by_cases v : c = d <;> simp [test,indicator,u,v]

private theorem one_eval (a : E) (w : E → ℂ) : ∑ i, indicator {a} i * w i = w a := by
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · simp [indicator]
  intro b _ n
  simp [indicator,n]

private theorem two_eval (a b : E) (w : E → ℂ) :
    ∑ i, (indicator {a} + indicator {b}) i * w i = w a + w b := by
  simp only [Pi.add_apply,add_mul,sum_add_distrib,one_eval]

theorem sum_pair (w : E → E → ℂ) (a b : E) :
    evaluate w (indicator {a} + indicator {b}) =
      w a a + w a b + (w b a + w b b) := by
  simp only [evaluate,← Finset.mul_sum,two_eval]

theorem sum_site (w : E → E → ℂ) (a : E) : evaluate w (indicator {a}) = w a a := by
  simp only [evaluate,← Finset.mul_sum,one_eval]

theorem cross {w v : E → E → ℂ} (p : ∀ x, evaluate w x = evaluate v x) (a b : E) :
    w a b + w b a = v a b + v b a := by
  have d (u : E) : w u u = v u u := by simpa only [sum_site] using p (indicator {u})
  have k := p (indicator {a}+indicator {b})
  rw [sum_pair,sum_pair,d a,d b,← add_assoc,← add_assoc] at k
  exact add_left_cancel (by simpa only [add_assoc] using add_right_cancel k :
    v a a + (w a b + w b a) = v a a + (v a b + v b a))

variable {N : Set (Set E)} {q : (E → ℂ) → (E → ℂ) → E → ℂ} {m : E → E → E}

theorem response (g : Rule N q) (h : Binary.Responds N m)
    (f : E → F) (x : E → ℂ) (y : F → ℂ) (a : F) :
    push f (q x (y ∘ f)) a =
      evaluate (fun i j => test y a (f (m i j)) (f (m j i))) x := by
  have e : push f (q x (y ∘ f)) a = ∑ p : E × E,
      x (m p.1 p.2) * (x (m p.2 p.1) * test y a (f p.1) (f p.2)) := by
    rw [Fintype.sum_prod_type,push]
    refine sum_congr rfl fun i _ => ?_
    by_cases z : f i = a
    · simp only [if_pos z,g.formula,Q,h.signal_eq,Function.comp_apply,test,mul_assoc]
    simp only [if_neg z,test,mul_zero,sum_const_zero]
  rw [e,evaluate,← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (h.involutive.toPerm _) _ _ ?_
  intro p
  change _ = x (m p.1 p.2) * (x (m p.2 p.1) *
    test y a (f (m (m p.1 p.2) (m p.2 p.1))) (f (m (m p.2 p.1) (m p.1 p.2))))
  rw [h.exchange_back,h.exchange_back]

theorem at_input (g : Rule N q) (h : Binary.Responds N m) (x y : E → ℂ) (a : E) :
    q x y a = evaluate (fun i j => test y a (m i j) (m j i)) x := by
  simpa only [push_id,Function.comp_id,id_eq] using response g h id x y a

variable [Fintype F]

theorem sum_push (f : E → F) (x : E → ℂ) (w : F → ℂ) :
    ∑ a, push f x a * w a = ∑ i, x i * w (f i) := by
  simp only [push,Finset.sum_mul]
  rw [sum_comm]
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]

theorem push_form (f : E → F) (x : E → ℂ) (w : F → F → ℂ) :
    evaluate w (push f x) = evaluate (fun i j => w (f i) (f j)) x := by
  simp only [evaluate,← Finset.mul_sum,sum_push]

#print axioms support
#print axioms cross
#print axioms response
#print axioms at_input
#print axioms push_form

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Shared.Transfer
