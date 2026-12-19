import GaloisForLFunctions.HTGeometry.UniformObservations.PointedPhases

/-!
# Complete classification of steps relative to one event

An unmarked linear step compatible with all symmetries carries
only a common phase. Fix one elementary input. There is now one
phase per nontrivial axis, with equality forced on a square.
Every listed choice works for every complex linear symmetry, even
one that does not carry coordinate probes to coordinate probes.
The inverse and composition of the steps follow from the formula.
-/

open Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Motion

open Mixture

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Multiply the complement of a projection by a scalar. -/
def spin (a : ℂ) (P : V → V) (z : V) := a • z + (1-a) • P z

theorem spin_map {e : V ≃ₗ[ℂ] V} {P Q : V → V} (f : ∀ z, e (P z) = Q (e z)) (a : ℂ) (z : V) :
    e (spin a P z) = spin a Q (e z) := by
  rw [spin,spin,e.map_add,e.map_smul,e.map_smul,f]

variable {E : Type*} {N : Set (Set E)} {m : E → E → E} (h : Binary.Responds N m)
    {o : E} {a b : ℂ}

theorem pivot_at (o : E) (a b : ℂ) (z : E → ℂ) (x : E) :
    pivot h o a b z x = weightsAt h o a b x * z x := rfl

theorem pivot_point (o : E) (a b : ℂ) : pivot h o a b (point o) = point o := by
  rw [pivot,mult_point,weight_base,one_smul]

theorem lift_product {I : Type*} [DecidableEq I] (i j : I) (a b : ℂ) :
    liftPhase i (a*b) j = liftPhase i a j * liftPhase i b j := by
  by_cases eq : j = i <;> simp [liftPhase,eq]

theorem pivot_product (o : E) (a b c d : ℂ) (z : E → ℂ) :
    pivot h o a b (pivot h o c d z) = pivot h o (a*c) (b*d) z := by
  funext x
  simp only [pivot_at,weightsAt,lift_product]
  ac_rfl

theorem pivot_one (o : E) (z : E → ℂ) : pivot h o 1 1 z = z := by
  funext x
  simp [pivot_at,weightsAt,liftPhase]

theorem pivot_injective (o : E) (l : ∃ x, h.roles.row x ≠ h.roles.row o)
    (r : ∃ y, h.roles.col y ≠ h.roles.col o) {a b c d : ℂ}
    (e : pivot h o a b = pivot h o c d) : a = c ∧ b = d := by
  obtain ⟨x,u⟩ := l
  obtain ⟨y,v⟩ := r
  have eq (i : E) : weightsAt h o a b i = weightsAt h o c d i := by
    have f := congrArg (fun T : (E → ℂ) →ₗ[ℂ] (E → ℂ) => T (point i) i) e
    simpa only [pivot_at,point_self,mul_one] using f
  exact ⟨by simpa only [on_row_change h _ _ u] using eq (m x o),
    by simpa only [on_col_change h _ _ v] using eq (m o y)⟩

variable [Fintype E]

theorem spin_first (o : E) (a : ℂ) (z : E → ℂ) (x : E) :
    spin a (first m o) z x = liftPhase (h.roles.row o) a (h.roles.row x) * z x := by
  rw [spin,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,first_eq h,liftPhase]
  split <;> ring

theorem spin_last (o : E) (b : ℂ) (z : E → ℂ) (x : E) :
    spin b (last m o) z x = liftPhase (h.roles.col o) b (h.roles.col x) * z x := by
  rw [spin,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,last_eq h,liftPhase]
  split <;> ring

theorem spins (o : E) (a b : ℂ) (z : E → ℂ) :
    pivot h o a b z = spin a (first m o) (spin b (last m o) z) := by
  funext x
  rw [pivot_at,weightsAt,spin_first h,spin_last h,mul_assoc]

theorem spins_rev (o : E) (a b : ℂ) (z : E → ℂ) :
    pivot h o a b z = spin b (last m o) (spin a (first m o) z) := by
  funext x
  rw [pivot_at,weightsAt,spin_last h,spin_first h,mul_assoc,mul_left_comm]

theorem allowed (o : E) (u : normSq a = 1) (v : normSq b = 1)
    (g : Fintype.card h.roles.L = Fintype.card h.roles.R → a = b) :
    Step (accepted (returned N)) (point o) (pivot h o a b) := by
  refine ⟨?_,pivot_point h o a b,phases h _ _ (lift_unit _ u) (lift_unit _ v)⟩
  intro e f p z
  rcases filter_action h f p with ⟨l,r⟩ | ⟨eq,l,r⟩
  · rw [spins,spins,spin_map l,spin_map r]
  rw [spins_rev h o a b (e z),spins,spin_map l,spin_map r,g eq]

theorem step_iff (o : E) (T : (E → ℂ) →ₗ[ℂ] (E → ℂ)) :
    Step (accepted (returned N)) (point o) T ↔
    ∃ a b, normSq a = 1 ∧ normSq b = 1 ∧
      (Fintype.card h.roles.L = Fintype.card h.roles.R → a = b) ∧ T = pivot h o a b := by
  refine ⟨Step.form h,?_⟩
  rintro ⟨a,b,u,v,g,rfl⟩
  exact allowed h o u v g

include h in
theorem Step.undo {T : (E → ℂ) →ₗ[ℂ] (E → ℂ)} (s : Step (accepted (returned N)) (point o) T) :
    ∃ U, Step (accepted (returned N)) (point o) U ∧
      ∀ z, T (U z) = z ∧ U (T z) = z := by
  obtain ⟨a,b,u,v,g,rfl⟩ := Step.form h s
  refine ⟨pivot h o (conj a) (conj b),
    allowed h _ ((normSq_conj a).trans u) ((normSq_conj b).trans v)
      (fun e => congrArg _ (g e)),fun z => ?_⟩
  rw [pivot_product,pivot_product,mul_comm (conj a),mul_comm (conj b),
    mul_conj,mul_conj,u,v,ofReal_one,pivot_one]
  exact ⟨rfl,rfl⟩

include h in
theorem unmarked_iff [Nonempty E] (T : (E → ℂ) →ₗ[ℂ] (E → ℂ)) :
    Central (accepted (returned N)) T ∧ Keeps (accepted (returned N)) T ↔
    ∃ c : ℂ, normSq c = 1 ∧ ∀ z, T z = c • z := by
  rw [central_iff h]
  have diag {c : ℂ} (g : ∀ z, T z = c • z) : T = multiply (fun _ => c) :=
    LinearMap.ext fun z => g z
  constructor
  · rintro ⟨⟨c,g⟩,k⟩
    rw [diag g,keeps_mult_iff h] at k
    exact ⟨c,k.1 (Classical.arbitrary E),g⟩
  rintro ⟨c,u,g⟩
  refine ⟨⟨c,g⟩,?_⟩
  rw [diag g,keeps_mult_iff h]
  exact ⟨fun _ => u,fun x y => by rw [h.signal_eq]⟩

#print axioms pivot_product
#print axioms pivot_injective
#print axioms spins
#print axioms allowed
#print axioms step_iff
#print axioms Step.undo
#print axioms unmarked_iff

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Motion
