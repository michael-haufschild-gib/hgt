import GaloisForLFunctions.HTGeometry.UniformObservations.SharedResponse

/-!
# The unique response from calibration and local symmetry

A compatible input pair can give a new nonzero answer only on a
compatible output pair with the same single detections. There it
exhausts the common neighbourhood, so the full calibration gives
the answer. Two-site determination extends the conclusion.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Shared

open Quadratic

variable {E : Type*} [Fintype E] {N : Set (Set E)} {a b i j : E}
    {q r : (E → ℂ) → (E → ℂ) → E → ℂ}

namespace Rule

variable (f : Rule N q)
include f

/-- When two compatible inputs both block the two output sites, a
touching output pair would violate the sign test through the first input. -/
theorem vanishes (n : ¬ Touch N a b) (t : Touch N i j)
    (p : Touch N i a ∧ Touch N a j) (w : Touch N i b ∧ Touch N b j) :
    q (indicator {a,b}) (indicator {j}) i = 0 := by
  have l : i ≠ a := by rintro rfl; exact n w.1
  have k : i ≠ b := by rintro rfl; exact n p.1.flip
  have u : q (indicator {a}) (indicator {j}) i = 0 := by rw [f.singleton]; simp [indicator,l]
  have v : q (indicator {b}) (indicator {j}) i = 0 := by rw [f.singleton]; simp [indicator,k]
  by_contra h
  let d : Link N := ⟨i,a,l,p.1⟩
  have e := f.detects (fun z => n (.inl z)) u v h d
  have z : j ∈ d.line := ⟨t,p.2⟩
  exact n (((e.mp (iff_of_true d.src_mem z)).mp d.dst_mem).2)

theorem on_replacement (n : ¬ Touch N i j) {S : Set E} (h : Replacement N i j S) :
    q (indicator S) (indicator {j}) i = 1 := by
  have e : q (indicator S) (indicator {j}) i = q 1 (indicator {j}) i := by
    apply f.depends
    exact fun _ l r => if_pos (h.exhaustive n l r)
  rw [e,f.full,Pi.one_apply]

theorem pair_agrees (g : Rule N r) (a b i j : E) :
    q (indicator {a,b}) (indicator {j}) i = r (indicator {a,b}) (indicator {j}) i := by
  by_cases t : Touch N a b
  · rw [f.calibrate t,g.calibrate t]
  by_cases p : Touch N i a ∧ Touch N a j
  · by_cases w : Touch N i b ∧ Touch N b j
    · by_cases n : Touch N i j
      · rw [f.vanishes t n p w,g.vanishes t n p w]
      by_cases e : Replacement N i j {a,b}
      · rw [f.on_replacement n e,g.on_replacement n e]
      exact (by_contra (fun h => e (f.replacement n h)) :
        q (indicator {a,b}) (indicator {j}) i = 0).trans
        (by_contra fun h => e (g.replacement n h)).symm
    rw [Set.pair_comm,f.drop w,g.drop w,f.singleton,g.singleton]
  rw [f.drop p,g.drop p,f.singleton,g.singleton]

theorem unique (g : Rule N r) : q = r :=
  f.phase.determined g.phase f.silent g.silent (f.pair_agrees g)

/-- The original exclusion relation is itself read by a single coefficient. -/
theorem reads (i j : E) :
    q (indicator {i,j}) (indicator {j}) i = if Touch N i j then 1 else 0 := by
  by_cases t : Touch N i j
  · rw [f.calibrate t,if_pos t]
    simp [indicator]
  rw [f.drop (i := i) (a := i) (j := j) (fun u => t u.2),
    f.different (fun e => t (.inl e)),if_neg t]

end Rule

variable {m : E → E → E}

omit [Fintype E] in
theorem sign_rule (h : Binary.Responds N m) (l : Link N) (i j : E) :
    sign l (m i j) * sign l (m j i) = sign l i * sign l j := by
  apply (balance _ _ _ _ _).mpr
  rcases follows h l with u|u
  · rw [u,u]
  rw [u,u]
  exact iff_comm

omit [Fintype E] in
theorem off_pair (t : Touch N a b) (n : ¬ Touch N i j) :
    indicator {a,b} i * indicator {a,b} j = 0 := by
  by_contra v
  have k (x : E) (h : indicator {a,b} x ≠ 0) : x = a ∨ x = b := by
    by_contra w
    exact h (if_neg (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using w))
  rcases k i (left_ne_zero_of_mul v) with rfl|rfl <;>
    rcases k j (right_ne_zero_of_mul v) with rfl|rfl <;>
    first | exact n (.inl rfl) | exact n t | exact n t.flip

theorem canonical (h : Binary.Responds N m) : Rule N (Q N) := by
  have f := Phase.induced h.pairs
  refine ⟨f.1,f.silent_of_pairs h.pairs,one_column _,?_,?_,?_⟩
  · intro a b t i j
    rw [column]
    by_cases n : Touch N i j
    · rw [signal,Matrix.of_apply,if_pos n]
    rw [h.signal_eq,off_pair t (h.changes n),off_pair t n]
  · intro i j x z p
    rw [column,column,h.signal_eq,h.signal_eq,p _ (h.reaches i j) (h.reversed.reaches j i).flip,
      p (m j i) (h.reversed.reaches i j) (h.reaches j i).flip]
  intro l x y
  funext i
  rw [changeSign,Q,Q,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [h.signal_eq,h.signal_eq,changeSign,changeSign,changeSign,map_mul,real,
    mul_mul_mul_comm (sign l (m i j)) _ (sign l (m j i)),sign_rule h]
  calc
    _ = (sign l j * sign l j) *
        (sign l i * (x (m i j) * x (m j i) * conj (y j))) := by ac_rfl
    _ = _ := by rw [self_inverse,one_mul]

theorem rule_iff (N : Set (Set E)) : (∃ q, Rule N q) ↔ Replaces N := by
  refine ⟨fun ⟨_,f⟩ => f.replaces,fun v => ?_⟩
  obtain ⟨_,h⟩ := v.rectangle
  exact ⟨_,canonical h⟩

theorem selection (N : Set (Set E)) : Replaces N ↔ ∃! q, Rule N q := by
  refine ⟨fun v => ?_,fun ⟨_,f,_⟩ => f.replaces⟩
  obtain ⟨_,h⟩ := (rule_iff N).mpr v
  exact ⟨_,h,fun _ f => f.unique h⟩

theorem Rule.formula (f : Rule N q) : q = Q N := by
  obtain ⟨_,h⟩ := f.replaces.rectangle
  exact f.unique (canonical h)

theorem Rule.incidence (f : Rule N q) : Phase.Fits N q := by
  obtain ⟨_,h⟩ := f.replaces.rectangle
  rw [f.formula]
  exact Phase.induced h.pairs

theorem Rule.algebra (f : Rule N q) :
    Fundamental q ∧ Jordan (polarize q) ∧ diagonalOf (polarize q) = q := by
  obtain ⟨_,h⟩ := f.replaces.rectangle
  rw [f.formula]
  exact ⟨fundamental h,system (fundamental h)⟩

#print axioms Rule.vanishes
#print axioms Rule.pair_agrees
#print axioms Rule.unique
#print axioms Rule.reads
#print axioms canonical
#print axioms rule_iff
#print axioms selection
#print axioms Rule.formula
#print axioms Rule.incidence
#print axioms Rule.algebra

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Shared
