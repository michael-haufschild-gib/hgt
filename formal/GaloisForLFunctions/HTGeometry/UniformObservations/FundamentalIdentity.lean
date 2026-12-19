import GaloisForLFunctions.HTGeometry.UniformObservations.QuadraticSignal

/-!
# One fundamental identity forces the composition law

The inputs in the finite test are indicators. The all-ones tests force
exchange of compatible pairs. Omitting one site then singles out its far
neighbours. The same identity forces their indicator to be pure, ruling
out every obstruction to a consistent order. The converse is the
associative calculation (XYᴴX)Zᴴ(XYᴴX) = X(Y(XZᴴX)ᴴY)ᴴX.
-/

open Finset Matrix Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Quadratic

open Activation Mixture

variable {E : Type*} [Fintype E] {N : Set (Set E)} {m : E → E → E}

theorem sandwich (p : Pairs N) (x : E → ℂ) (o i j : E) :
    Q N x (Q N (indicator {o}) (Q N x (indicator {j}))) i =
      Q N x (indicator {o}) i * Q N x (indicator {o}) j := by
  rw [at_site p,scale_second,conj_conj,Pi.smul_apply,smul_eq_mul,column,column,column,
    Reading.symmetric N x j o,mul_comm]

/-- A column with its own site suppressed is a mask determined only by exclusion. -/
theorem far (N : Set (Set E)) (o x : E) :
    Q N (indicator {o}ᶜ) (indicator {o}) x = if Touch N o x then 0 else 1 := by
  rw [column,Reading.symmetric N _ o x,signal,Matrix.of_apply]
  split
  · have k : indicator {o}ᶜ o = 0 := if_neg (fun f => f rfl)
    rw [k,zero_mul]
  next t =>
    apply prod_eq_one
    intro i u
    apply if_pos
    intro e
    have eq : i = o := e
    exact t (eq ▸ (mem_filter.mp u).2.2)

theorem from_far (p : Pairs N) (o : E)
    (f : Fixed N (Q N (indicator {o}ᶜ) (indicator {o}))) :
    ∃ m, Binary.Responds N m := by
  apply (centre_iff p o).mp
  intro x a b c
  obtain ⟨y,g⟩ := p.second c.2.2.2.1 c.2.1.flip c.2.2.1
  have u := (crossing_iff_claw g c.2.2.2.1).mpr c
  obtain ⟨s,t,q⟩ := p.partner u.misses
  have d := p.reciprocal u.misses q
  have l : ¬ Touch N o s := fun r => u.2.2 _ r d.left.2 d.left.1
  have r : ¬ Touch N o t := fun v => u.2.2 _ v d.right.2 d.right.1
  have eq := f x y
  rw [d.signal_eq q.1,far,far,far,if_neg l,if_neg r,if_pos u.1,one_mul,zero_mul] at eq
  exact one_ne_zero eq

/-- Testing one output coordinate at the constant input and all columns
at the punctured input is sufficient. No factors are named. -/
def Checks (N : Set (Set E)) (o : E) : Prop :=
  (∀ s : Finset E, s.card ≤ 2 →
    Q N (Q N 1 (indicator (s : Set E))) (indicator {o}) o =
      Q N 1 (Q N (indicator (s : Set E)) (Q N 1 (indicator {o}))) o) ∧
  ∀ j, Q N (Q N (indicator {o}ᶜ) (indicator {o})) (indicator {j}) =
    Q N (indicator {o}ᶜ) (Q N (indicator {o}) (Q N (indicator {o}ᶜ) (indicator {j})))

theorem checked {o : E} (t : Checks N o) : ∃ m, Binary.Responds N m := by
  have a (s : Finset E) (k : s.card ≤ 2) := (count_at N s o).mp (t.1 s k)
  have c : Counts N := by
    constructor
    · intro x
      simpa only [coe_singleton,card_singleton,one_pow] using
        a {x} (by rw [card_singleton]; decide)
    intro x y n
    have neq : x ≠ y := fun e => n (.inl e)
    have r := a {x,y} (by rw [card_pair neq])
    rw [coe_pair,card_pair neq] at r
    exact r
  apply from_far c.pairs o
  intro i j
  rw [← column,t.2 j,sandwich c.pairs]

theorem matrix_rule (h : Binary.Responds N m) (x y : E → ℂ) :
    Q N x y = contract m x y x := by
  funext i
  rw [Q,contract]
  exact sum_congr rfl fun j _ => by rw [h.signal_eq,mul_right_comm]

theorem representation (h : Binary.Responds N m) (x y : E → ℂ) :
    h.matrix (Q N x y) = h.matrix x * (h.matrix y)ᴴ * h.matrix x := by
  rw [matrix_rule h,h.contract_matrix,triple]

theorem fundamental (h : Binary.Responds N m) : Fundamental (Q N) := by
  intro x y z
  apply h.matrix_injective
  simp only [representation h,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem check_iff (N : Set (Set E)) (o : E) : Checks N o ↔ Fundamental (Q N) := by
  refine ⟨fun t => ?_,fun f => ⟨fun _ _ => congrFun (f _ _ _) o,fun _ => f _ _ _⟩⟩
  obtain ⟨m,h⟩ := checked t
  exact fundamental h

theorem fundamental_iff (N : Set (Set E)) :
    Fundamental (Q N) ↔ ∃ m, Binary.Responds N m := by
  refine ⟨fun f => ?_,fun ⟨_,h⟩ => fundamental h⟩
  by_cases e : Nonempty E
  · obtain ⟨o⟩ := e
    exact checked ((check_iff N o).mpr f)
  exact ⟨fun x _ => x,fun x => (e ⟨x⟩).elim,fun x => (e ⟨x⟩).elim,fun x => (e ⟨x⟩).elim⟩

theorem geometry_iff (N : Set (Set E)) :
    Mixes (accepted (returned N)) ↔ Fundamental (Q N) :=
  (mixes_iff N).trans (fundamental_iff N).symm

#print axioms far
#print axioms from_far
#print axioms checked
#print axioms representation
#print axioms fundamental
#print axioms check_iff
#print axioms fundamental_iff
#print axioms geometry_iff

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Quadratic
