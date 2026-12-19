import GaloisForLFunctions.HTGeometry.UniformObservations.OriginCount

/-!
# One sign change measures the number of compatible partners

Change just the reference from +1 to -1. Every compatible pair through
that point contributes eight to the shortfall from the maximum. This
requires the pair exchange alone, before the existence of composition.
-/

open Finset Complex
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Reading

open Activation Mixture

variable {E : Type*} {N : Set (Set E)} {x y a b : E}

def pulse (o x : E) : ℂ := if x = o then -1 else 1

private def hit (N : Set (Set E)) (o : E) (t : E × E) : ℝ :=
  if Touch N t.1 t.2 then 0 else if t.1 = o ∨ t.2 = o then 1 else 0

private theorem pulse_mul (o : E) (n : ¬ Touch N x y) :
    pulse o x * pulse o y = if x = o ∨ y = o then -1 else 1 := by
  by_cases e : x = o
  · have d : y ≠ o := fun f => n (.inl (e.trans f.symm))
    rw [pulse,pulse,if_pos e,if_neg d,if_pos (.inl e),mul_one]
  simp only [pulse,e,if_false,one_mul,false_or]

theorem different (g : Opposite N a b x y) (o : E) :
    x = o ∨ y = o → ¬ (a = o ∨ b = o) := by
  rintro (rfl|rfl) (rfl|rfl)
  · exact g.1 g.left.2
  · exact g.1 g.left.1
  · exact g.1 g.right.2
  exact g.1 g.right.1

variable [Fintype E]

/-- The number of compatible alternatives to the reference. -/
def partners (N : Set (Set E)) (o : E) : ℕ :=
  (univ.filter fun x => ¬ Touch N o x).card

theorem partition (N : Set (Set E)) (o : E) :
    (rejected (accepted (returned N)) o).card + 1 + partners N o = Fintype.card E := by
  have h : univ.filter (Touch N o) = insert o (rejected (accepted (returned N)) o) := by
    ext x
    rw [mem_filter,and_iff_right (mem_univ _),mem_insert,mem_rejected]
    by_cases d : o = x
    · subst x
      exact iff_of_true (.inl rfl) (.inl rfl)
    rw [or_iff_right (show x ≠ o from fun e => d e.symm),and_iff_right d]
  have t := card_filter_add_card_filter_not (s := univ) (Touch N o)
  have p : o ∉ rejected (accepted (returned N)) o := fun e => ((mem_rejected _ _ _).mp e).1 rfl
  rw [h,card_insert_of_notMem p,card_univ] at t
  exact t

private theorem hit_sum (N : Set (Set E)) (o : E) :
    ∑ t : E × E, hit N o t = 2 * (partners N o : ℝ) := by
  let f (x : E) : ℝ := if ¬ Touch N o x then 1 else 0
  have eq (x y : E) : hit N o (x,y) =
      (if x = o then f y else 0) + (if y = o then f x else 0) := by
    have self : Touch N o o := .inl rfl
    by_cases u : x = o
    · subst x
      by_cases v : y = o
      · subst y
        simp only [hit,f,self,not_true_eq_false,if_false,if_true,add_zero]
      simp only [hit,f,v,true_or,if_true,if_false,add_zero,ite_not]
    by_cases v : y = o
    · subst y
      simp only [hit,f,u,touch_symm N x o,or_true,if_true,if_false,zero_add,ite_not]
    simp only [hit,u,v,false_or,if_false,ite_self,zero_add]
  rw [Fintype.sum_prod_type]
  simp only [eq,sum_add_distrib]
  rw [sum_comm (f := fun x y => if x = o then f y else 0)]
  simp only [sum_ite_eq',mem_univ,if_true,two_mul,f,sum_boole,partners]

private theorem contribution (p : Pairs N) (o : E) (t : E × E) :
    normSq (signal N (pulse o) t.1 t.2 - pulse o t.1 * pulse o t.2) =
      4 * (hit N o t + hit N o (p.perm t)) := by
  have r : Related N t (p.perm t) := p.turns t
  rw [p.signal_perm]
  rcases r with ⟨u,e⟩|⟨n,g,_⟩
  · rw [← e,hit,if_pos u,sub_self,normSq_zero,zero_add,mul_zero]
  rw [pulse_mul o g.1,pulse_mul o n,hit,hit,if_neg g.1,if_neg n]
  by_cases l : t.1 = o ∨ t.2 = o
  · rw [if_pos l,if_pos l,if_neg (different g o l),if_neg (different g o l)]
    norm_num [normSq_sub]
  rw [if_neg l,if_neg l]
  split <;> norm_num [normSq_sub]

theorem pulse_mass (o : E) : mass (pulse o) = (Fintype.card E : ℝ) := by
  have u (x : E) : normSq (pulse o x) = 1 := by
    rw [pulse]
    split <;> simp only [normSq_neg,normSq_one]
  simp only [mass,u,sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem pulse_score (p : Pairs N) (o : E) :
    (returned N (pulse o)).re = (Fintype.card E : ℝ)^2 - 8 * partners N o := by
  have q := p.lossless.identity (pulse o)
  unfold defect at q
  simp only [contribution p,pulse_mass,← Finset.mul_sum,sum_add_distrib] at q
  rw [Equiv.sum_comp p.perm (hit N o),hit_sum] at q
  linarith only [q]

#print axioms partition
#print axioms pulse_mass
#print axioms pulse_score

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Reading
