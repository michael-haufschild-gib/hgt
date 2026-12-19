import GaloisForLFunctions.HTGeometry.Distinctions.Physics.PairSupport
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing.CalibratedClock
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing.Parameters
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing.CircuitBound

/-!
# Quadratic circuit complexity over the first projective period

Every coupling is positive and smaller than twice every other one.
A calibrated pair fixes the clock and certifies the first return.
Two-copy tests identify every edge. A typical date in the period
nevertheless requires quadratically many two-qubit gates.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing

open MeasureTheory Set SharpOccupation Real
open scoped Matrix.Norms.L2Operator

variable {n N p : ℕ}

/-- A scalar identity return forces all diagonal phases to agree. -/
private theorem no_early_return (a : 2 ≤ N) (b : 2*N ≤ n) (v : Edge N → ZMod p)
    (sep : ∀ k : ℕ, 0 < k → k < p → ∃ x, cos (k*step N*calibrated a b v x) ≤ 0)
    {t : ℝ} (h : 0 < t) (l : t < p*step N) (z : ℂ) :
    unitaryEvolution (model (calibrated a b v)).val t ≠ z • (1 : Register n) := by
  intro e
  rw [evolution] at e
  refine first_return a b v sep h l ⟨z,fun x => ?_⟩
  have f := congrArg (fun R : Register n => R x x) e
  simpa using f

theorem side_two {d : ℕ} (h : 2 ≤ d) : 2 ≤ side d := by
  unfold side
  have := Nat.one_le_pow 2 d (by omega)
  omega

/-- A fully specified system size and a finite search for its rational
weights. The width offset r may be any natural number.
The circuit count refers to the original wires, projective operator error
one tenth, arbitrary ordered pairs, and arbitrary SU(4) gates. -/
theorem calibrated_circuit_family (r : ℕ) :
    let n := r+128
    let d := size n
    let N := side d
    let a := side_two (sizes (n := n) (by omega)).1
    let b := (sizes (n := n) (by omega)).2.1
    ∃ p : ℕ, p.Prime ∧ d^(2*quarter d) < p ∧ p ≤ 2*d^(2*quarter d) ∧
      ∃ v : Edge N → ZMod p,
        let E := calibrated a b v
        let H := model E
        let T := p*step N
        Function.Injective (graph a b) ∧ (∀ e, (graph a b e).card = 2) ∧
        (∀ e, 1/denominator N ≤ liftedWeight v e ∧ liftedWeight v e < 2/denominator N) ∧
        (∀ K, Fits K (cube E) ↔ ∀ e, graph a b e ∈ K) ∧
        (∀ s : Finset (Fin n), s.card = 2 →
          (ResolvedReplicaDetects (cube E) 2 (contrast s) ↔ ∀ e, s ≠ graph a b e)) ∧
        ‖H.val‖ ≤ 1 ∧ 0 < T ∧ Function.Periodic (unitaryEvolution H.val) T ∧
        (∀ t ∈ Ioo 0 T, ∀ z : ℂ, unitaryEvolution H.val t ≠ z • (1 : Register n)) ∧
        (∀ t, DiagonalSynthesis.Realizes (N*N+1) (unitaryEvolution H.val t)) ∧
        (∀ s : ℕ, s ≤ N*N/4096 → ∀ u : ℝ,
          visitFraction H s (1/10) u (u+T) ≤ 1/(d:ℝ)^quarter d) ∧
        ∀ u : ℝ, visitFraction H (n^2/262144) (1/10) u (u+T) ≤ 1/(2:ℝ)^(n^2/256) := by
  let n := r+128
  let d := size n
  let N := side d
  have hn : 128 ≤ n := by unfold n; omega
  obtain ⟨hd,b,u⟩ := sizes hn
  have a := side_two hd
  obtain ⟨p,hp,l,g,v,test⟩ := sized_table hd
  have sep (k : ℕ) (kl : 0 < k) (ku : k < p) :=
    calibrated_clock a b hp.pos v k (test k kl ku)
  have z : calibrated a b v (fun _ => false) = 0 :=
    pair_zero (graph_two a b) (liftedWeight v)
  have share (s : ℕ) (hs : s ≤ N*N/4096) (t : ℝ) :
      visitFraction (model (calibrated a b v)) s (1/10) t (t+p*step N) ≤ 1/(d:ℝ)^quarter d := by
    have count : netBudget n s * d^quarter d ≤ p := by
      apply (Nat.mul_le_mul_right _ (quadratic_budget hd u hs)).trans
      rw [← pow_add,← two_mul]
      exact l.le
    simpa only [Nat.cast_pow] using gate_share z hp.pos (step_pos N) sep hp.pos le_rfl
      (by positivity) count t
  obtain ⟨exactModel,read⟩ := calibrated_support a b v
  refine ⟨p,hp,l,g,v,graph_injective a b,graph_two a b,comparable_weights hp.pos v,
    exactModel,read,model_bound zero_le_one (calibrated_bound a b hp.pos v),
    mul_pos (Nat.cast_pos.mpr hp.pos) (step_pos N),?_,
    fun _ t => no_early_return a b v sep t.1 t.2,?_,share,fun t => ?_⟩
  · intro t
    rw [evolution,evolution]
    exact congrArg Matrix.diagonal (funext fun x => calibrated_period a b hp.pos v x t)
  · intro t
    simpa only [calibrated,Fintype.card_option,Fintype.card_prod,Fintype.card_fin] using
      pair_synthesis (graph_two a b) (liftedWeight v) t
  obtain ⟨low,scale,_⟩ := budget_sizes hn
  have e : (2:ℕ)^(n^2/256) ≤ (size n)^quarter (size n) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) scale).trans (Nat.pow_le_pow_left hd _)
  exact (share _ low t).trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast e))

#print axioms calibrated_circuit_family

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing
