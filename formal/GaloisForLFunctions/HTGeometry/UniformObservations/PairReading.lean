import GaloisForLFunctions.HTGeometry.UniformObservations.Mixing

/-!
# One yes/no input for each pair of named alternatives

A fixed pair of opposite dyadic amplitudes separates every excluded
pair from every compatible one. Both the empty product and the product
over a nonempty collection of common blockers land inside the window.
There is no reality, closure or degree hypothesis.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Reading

open Mixture

variable {E : Type*} {x y : E}

/-- The direction of the probe may be chosen independently on each pair. -/
def probe (x y i : E) : ℂ :=
  if i = x then 15/16 else if i = y then -(6/16) else 0

theorem left (x y : E) : probe x y x = 15/16 := if_pos rfl

theorem right (n : x ≠ y) : probe x y y = -(6/16) := by
  rw [probe,if_neg n.symm,if_pos rfl]

theorem outside {i : E} (a : i ≠ x) (b : i ≠ y) : probe x y i = 0 := by
  rw [probe,if_neg a,if_neg b]

variable [Fintype E] {N M : Set (Set E)}

theorem dark (d : ¬ Touch N x y) :
    signal N (probe x y) x y = if neighbours N x y = ∅ then 1 else 0 := by
  rw [signal,Matrix.of_apply,if_neg d]
  split
  · next h => rw [h,prod_empty]
  next h =>
    obtain ⟨i,u⟩ := nonempty_iff_ne_empty.mpr h
    obtain ⟨l,r⟩ := (mem_filter.mp u).2
    exact prod_eq_zero u (outside (fun e => d (e ▸ r)) (fun e => d (e ▸ l)))

theorem symmetric (N : Set (Set E)) (z : E → ℂ) (x y : E) :
    signal N z y x = signal N z x y := by
  have eq : neighbours N y x = neighbours N x y := by
    apply filter_congr
    intro i _
    exact ⟨fun e => ⟨e.2.flip,e.1.flip⟩,fun e => ⟨e.2.flip,e.1.flip⟩⟩
  rw [signal,Matrix.of_apply,Matrix.of_apply,eq,touch_symm N y x,mul_comm (z y)]

theorem value (N : Set (Set E)) (n : x ≠ y) :
    returned N (probe x y) =
      if Touch N x y then (68121/65536 : ℂ)
      else if neighbours N x y = ∅ then 5841/65536 else 51921/65536 := by
  let z := probe x y
  have two (f : E → ℂ) (g : ∀ i, z i = 0 → f i = 0) : ∑ i, f i = f x + f y := by
    rw [← sum_pair (f := f) n]
    symm
    apply sum_subset (subset_univ _)
    intro i _ h
    rw [mem_insert,mem_singleton,not_or] at h
    exact g _ (outside h.1 h.2)
  let f := fun i j => signal N z i j * conj (z i * z j)
  have fi (i : E) (e : z i = 0) : ∑ j, f i j = 0 := by
    simp only [f,e,zero_mul,map_zero,mul_zero,sum_const_zero]
  have fj (i j : E) (e : z j = 0) : f i j = 0 := by simp only [f,e,mul_zero,map_zero]
  have diag (i : E) : signal N z i i = z i * z i := by
    rw [signal,Matrix.of_apply,if_pos (show Touch N i i from .inl rfl)]
  rw [returned_eq,Fintype.sum_prod_type]
  change ∑ i, ∑ j, f i j = _
  rw [two _ fi,two _ (fj x),two _ (fj y)]
  unfold f
  rw [symmetric N z x y,diag,diag]
  have a : z x = 15/16 := left _ _
  have b : z y = -(6/16) := right n
  by_cases t : Touch N x y
  · have e : signal N z x y = z x * z y := by rw [signal,Matrix.of_apply,if_pos t]
    rw [if_pos t,e,a,b]
    norm_num [conj_ofNat]
  rw [if_neg t,a,b,show signal N z x y = _ from dark t]
  split <;> norm_num [conj_ofNat]

theorem read (N : Set (Set E)) (n : x ≠ y) :
    probe x y ∈ accepted (returned N) ↔ ¬ Touch N x y := by
  rw [accepted,Set.mem_setOf_eq,value N n]
  split
  · next t => norm_num [t]
  next t =>
    split <;> norm_num [t]

theorem read_pair (N : Set (Set E)) (n : x ≠ y) :
    probe x y ∈ accepted (returned N) ↔ ({x,y} : Set E) ∈ N := by
  rw [read N n,Touch,or_iff_right n,not_not]

theorem signal_congr (h : ∀ x y, Touch N x y ↔ Touch M x y) (z : E → ℂ) (x y : E) :
    signal N z x y = signal M z x y := by
  have eq : neighbours N x y = neighbours M x y :=
    filter_congr fun i _ => and_congr (h x i) (h i y)
  rw [signal,signal,Matrix.of_apply,Matrix.of_apply,eq,h x y]

theorem score_congr (h : ∀ x y, Touch N x y ↔ Touch M x y) : returned N = returned M := by
  funext z
  simp only [returned_eq,signal_congr h]

/-- A complete invariant of the scalar even outside the coherent class. -/
theorem finite_test : returned N = returned M ↔
    ∀ x y : E, x ≠ y →
      (probe x y ∈ accepted (returned N) ↔ probe x y ∈ accepted (returned M)) := by
  refine ⟨fun e _ _ _ => by rw [e],fun f => score_congr fun x y => ?_⟩
  by_cases d : x = y
  · exact iff_of_true (.inl d) (.inl d)
  rw [Touch,Touch,← read_pair N d,← read_pair M d,f x y d]

theorem record_iff : accepted (returned N) = accepted (returned M) ↔ returned N = returned M :=
  ⟨fun e => finite_test.mpr fun _ _ _ => by rw [e],fun e => by rw [e]⟩

#print axioms value
#print axioms read
#print axioms read_pair
#print axioms score_congr
#print axioms finite_test
#print axioms record_iff

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Reading
