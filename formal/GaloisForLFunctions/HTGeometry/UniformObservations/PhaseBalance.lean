import GaloisForLFunctions.HTGeometry.UniformObservations.ReturnDefect

/-!
# What the imaginary part of the scalar counts

Illuminate a set with amplitude one and give one member phase i.
For a compatible pair the two ends contribute a negative sign and
the common blockers a positive sign. At full illumination the sum
over phase positions counts the excess of blockers over two.
No conservation, degree bound or action on pairs is assumed.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Reality

variable {E : Type*} [Fintype E] {N : Set (Set E)} {x y : E}

def pulse (S : Set E) (x a : E) : ℂ := if a ∈ S then if a = x then I else 1 else 0

def support (N : Set (Set E)) (x y : E) : Set E :=
  {t | t = x ∨ t = y ∨ Touch N x t ∧ Touch N t y}

def contribution (N : Set (Set E)) (z : E → ℂ) (x y : E) : ℝ :=
  (signal N z x y * conj (z x * z y)).im

theorem imaginary (N : Set (Set E)) (z : E → ℂ) :
    (returned N z).im = ∑ p : E × E, contribution N z p.1 p.2 := by
  rw [returned_eq,im_sum]
  rfl

theorem touching (t : Touch N x y) (z : E → ℂ) : contribution N z x y = 0 := by
  rw [contribution,signal,Matrix.of_apply,if_pos t,mul_conj,ofReal_im]

theorem missing {S : Set E} {z : E → ℂ} (g : ∀ a, a ∉ S → z a = 0)
    (e : x ∉ S ∨ y ∉ S) (N : Set (Set E)) : contribution N z x y = 0 := by
  rcases e with e|e
  · rw [contribution,g x e,zero_mul,map_zero,mul_zero,zero_im]
  · rw [contribution,g y e,mul_zero,map_zero,mul_zero,zero_im]

theorem excludes_ends (n : ¬Touch N x y) :
    x ∉ neighbours N x y ∧ y ∉ neighbours N x y :=
  ⟨fun u => n (mem_filter.mp u).2.2,fun u => n (mem_filter.mp u).2.1⟩

theorem on_pair (n : ¬ Touch N x y) :
    contribution N (pulse (support N x y) x) x y = -1 ∧
    contribution N (pulse (support N x y) x) y x = -1 := by
  have ne : y ≠ x := fun e => n (.inl e.symm)
  have u : x ∈ support N x y := .inl rfl
  have v : y ∈ support N x y := .inr (.inl rfl)
  have a : signal N (pulse (support N x y) x) x y = 1 := by
    rw [signal,Matrix.of_apply,if_neg n]
    apply prod_eq_one
    intro t h
    have w : t ∈ support N x y := .inr (.inr (mem_filter.mp h).2)
    have d : t ≠ x := fun e => (excludes_ends n).1 (e ▸ h)
    rw [pulse,if_pos w,if_neg d]
  have b : signal N (pulse (support N x y) x) y x = 1 := by
    rw [signal,Matrix.of_apply,if_neg (fun t => n t.flip)]
    apply prod_eq_one
    intro t h
    obtain ⟨l,r⟩ := (mem_filter.mp h).2
    have w : t ∈ support N x y := .inr (.inr ⟨r.flip,l.flip⟩)
    have d : t ≠ x := fun e => n (e ▸ l.flip)
    rw [pulse,if_pos w,if_neg d]
  simp only [contribution,a,b,pulse,u,v,ne,if_true,if_false,mul_one,one_mul,conj_im,I_im,and_self]

/-- Under full illumination a blocker contributes +1, an end contributes
−1 and a point outside this support contributes zero. -/
theorem weight (n : ¬Touch N x y) (t : E) :
    contribution N (pulse Set.univ t) x y =
      (if t ∈ neighbours N x y then (1 : ℝ) else 0) -
      (if t = x then 1 else 0) - (if t = y then 1 else 0) := by
  have d : x ≠ y := fun e => n (.inl e)
  obtain ⟨nx,ny⟩ := excludes_ends n
  have u : signal N (pulse Set.univ t) x y = if t ∈ neighbours N x y then I else 1 := by
    rw [signal,Matrix.of_apply,if_neg n]
    simp only [pulse,Set.mem_univ,if_true]
    exact prod_ite_eq' _ t (fun _ => I)
  rw [contribution,u]
  by_cases a : t = x
  · subst t
    simp [pulse,nx,d,d.symm]
  by_cases b : t = y
  · subst t
    simp [pulse,ny,d,d.symm]
  by_cases w : t ∈ neighbours N x y <;> simp [pulse,a,b,Ne.symm a,Ne.symm b,w]

def excess (N : Set (Set E)) (x y : E) : ℝ :=
  if Touch N x y then 0 else ((neighbours N x y).card : ℝ) - 2

theorem total (N : Set (Set E)) :
    ∑ t : E, (returned N (pulse Set.univ t)).im =
    ∑ p : E × E, excess N p.1 p.2 := by
  simp only [imaginary]
  rw [sum_comm]
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  change ∑ t : E, contribution N (pulse Set.univ t) a b = excess N a b
  by_cases n : Touch N a b
  · simp only [touching n,sum_const_zero,excess,if_pos n]
  have all : univ.filter (fun t => t ∈ neighbours N a b) = neighbours N a b := by
    ext t
    simp only [mem_filter,mem_univ,true_and]
  have singleton (x : E) : univ.filter (fun t => t = x) = {x} := by
    ext t
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
  simp only [weight n,sum_sub_distrib,sum_boole,all,singleton,card_singleton,Nat.cast_one,
    excess,if_neg n]
  ring

#print axioms on_pair
#print axioms weight
#print axioms total

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Reality
