import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling.DateClasses
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling.Packets

/-!
# Real energy gaps from finitely many pair probabilities

Three pairwise incommensurate dates remove the ambiguity in every
labelled gap up to one global reflection. All other finite schedules
admit examples with unequal absolute gaps and identical survival
probabilities for every population.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling

open Finset Real _root_.HTGeometry

variable {X : Type*} {E F : X → ℝ} {t u : ℝ} {a b : X} {T : Finset ℝ}

/-- Equality of all oriented differences. -/
def EqualGaps (E F : X → ℝ) := ∀ i j, E i - E j = F i - F j

/-- A single global sign ambiguity, shared by every difference. -/
def Congruent (E F : X → ℝ) := EqualGaps E F ∨ EqualGaps E (-F)

private def Relative (t : ℝ) (E F : X → ℝ) (a : X) :=
  ∀ x, phaseClockValue t (E x - E a) = phaseClockValue t (F x - F a)

private theorem relative (p : Pivot t E a b) (r : Matched t E F a b) :
    Relative t E F a ∨ Relative t E (-F) a := by
  rcases oriented p r.1 r.2 with e|e
  · exact .inl e
  right
  intro i
  rw [e,Pi.neg_apply,Pi.neg_apply,show -F i - -F a = -(F i - F a) by ring,
    phaseClockValue,phaseClockValue,mul_neg,Complex.ofReal_neg,neg_mul,Complex.exp_neg]

private theorem recover (ht : t ≠ 0) (q : Irrational (u/t))
    (e : Relative t E F a) (f : Relative u E F a) : EqualGaps E F := by
  have k (x : X) : E x - E a = F x - F a :=
    phaseClockPair_injective ht q (Prod.ext (e x) (f x))
  intro i j
  linarith only [k i,k j]

/-- The two rows at each date are selected using the first row only. -/
theorem recover_rows (d : TripleDates T)
    (h : ∀ t ∈ T, ∃ b, Pivot t E a b ∧ Matched t E F a b) : Congruent E F := by
  obtain ⟨t,at',u,au,v,av,nt,nu,r,s,q⟩ := d
  have phase (w : ℝ) (e : w ∈ T) : Relative w E F a ∨ Relative w E (-F) a := by
    obtain ⟨b,p,m⟩ := h w e
    exact relative p m
  rcases phase t at' with e|e <;> rcases phase u au with f|f
  · exact .inl (recover nt r e f)
  · rcases phase v av with g|g
    · exact .inl (recover nt s e g)
    exact .inr (recover nu q f g)
  · rcases phase v av with g|g
    · exact .inl (recover nu q f g)
    exact .inr (recover nt s e g)
  exact .inr (recover nt r e f)

theorem congruent_readings (h : Congruent E F) (t : ℝ) (i j : X) :
    reading t E i j = reading t F i j := by
  rcases h with e|e
  · rw [reading,reading,e i j]
  rw [reading,reading,e i j,Pi.neg_apply,Pi.neg_apply,show -F i - -F j = -(F i - F j) by ring,
    mul_neg,response,response,cos_neg]

private theorem shift {p : ℝ} (h : Turns t p) (y : ℝ) :
    cos (t * (p + y)) = cos (t * y) := by
  have e : phaseClockValue t (p + y) = phaseClockValue t y := by
    unfold Turns phaseClockValue at h
    simp only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero] at h
    rw [phaseClockValue,phaseClockValue,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add,h,
      one_mul]
  simpa only [phaseClockValue,Complex.exp_ofReal_mul_I_re] using congrArg Complex.re e

/-- Two periods hide one unequal real gap. -/
private theorem hidden_gaps (h : ¬TripleDates T) :
    ∃ x y : ℝ, x ≠ y ∧ x ≠ -y ∧ ∀ t ∈ T, cos (t*x) = cos (t*y) := by
  obtain ⟨p,q,np,nq,r⟩ := two_periods h
  refine ⟨(p+q)/2,(p-q)/2,fun e => nq (by linarith only [e]),
    fun e => np (by linarith only [e]),fun t a => ?_⟩
  rcases r t a with e|e
  · rw [show (p+q)/2 = p + -((p-q)/2) by ring,shift e,mul_neg,cos_neg]
  rw [show (p+q)/2 = q + (p-q)/2 by ring,shift e]

variable [Fintype X]

/-- Every preparation fails on the same two-level example. -/
theorem missed_dates [Nontrivial X] (h : ¬TripleDates T) :
    ∃ E F : X → ℝ, ¬Congruent E F ∧
      ∀ t ∈ T, ∀ w, survival w E t = survival w F t := by
  classical
  obtain ⟨x,y,b,c,g⟩ := hidden_gaps h
  obtain ⟨i,j,a⟩ := exists_pair_ne X
  let A := fun (v : ℝ) (k : X) => if k = i then v else 0
  refine ⟨A x,A y,?_,fun t m => all_weights_of_pairs ?_⟩
  · rintro (e|e)
    · exact b (by simpa only [A,if_pos rfl,if_neg a.symm,sub_zero] using e i j)
    exact c (by simpa only [A,if_pos rfl,if_neg a.symm,ite_true,Pi.neg_apply,neg_zero,sub_zero] using e i j)
  intro k l
  by_cases ek : k = i <;> by_cases el : l = i <;>
    simp [reading,response,A,ek,el,mul_neg,cos_neg,g t m]

#print axioms recover_rows
#print axioms congruent_readings
#print axioms missed_dates

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling
