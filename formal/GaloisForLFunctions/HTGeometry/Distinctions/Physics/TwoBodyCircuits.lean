import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing.CircuitBound
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing.Dyadic
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing.Bipartite
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing.Parameters

/-!
# Finite-time complexity on periodic, commuting two-body orbits

The first construction assigns one binary place to each pair. For
every register it gives a bound for every interval up to one period.
The second construction chooses a residue table on a bipartite graph.
Every register of at least 128 wires has such a bounded periodic model.
On all but an exponentially small fraction of each period the gate
cost at projective error 1/10 is quadratic, with exact synthesis in
a quadratic number of gates at every date.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing

open MeasureTheory Set SharpOccupation Real
open scoped Matrix.Norms.L2Operator

/-- Every term has weight a distinct inverse power of two. The
quarter-net occupation bound holds up to the displayed period. -/
theorem dyadic_circuits (n : ℕ) :
    let H := model (dyadicEnergy n)
    let T := (2:ℝ)^(n.choose 2)*π
    ‖H.val‖ ≤ 2 ∧ Function.Periodic (unitaryEvolution H.val) T ∧
    (∀ t, DiagonalSynthesis.Realizes (n.choose 2) (unitaryEvolution H.val t)) ∧
    ∀ (s : ℕ) (a L : ℝ), L ≤ T →
      volume.real (visitSet H s (1/10) ∩ Icc a (a+L)) ≤ netBudget n s * π := by
  refine ⟨model_bound (by norm_num) (dyadic_bound n),?_,?_,?_⟩
  · intro t
    rw [evolution,evolution]
    exact congrArg Matrix.diagonal (funext fun x => dyadic_period n x t)
  · intro t
    simpa only [dyadicEnergy,Fintype.card_fin] using pair_synthesis (pairAt_two n) dyadicWeight t
  intro s a L u
  exact gate_duration (pair_zero (pairAt_two n) dyadicWeight) (by positivity) pi_pos.le
    (dyadic_clock n) s le_rfl _ _ (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using u)

/-- The binary clock supplies a gate bound simultaneously at each
scale q through the number of pairs. -/
theorem dyadic_scales (n q : ℕ) (h : 2 ≤ n) (e : q ≤ n.choose 2) (a : ℝ) :
    visitFraction (model (dyadicEnergy n)) (q/(2*bitsPerGate n)) (1/10) a
      (a + (2:ℝ)^q*π) ≤ 1/(2:ℝ)^(q/2) := by
  have l : (2:ℕ)^q ≤ 2^(n.choose 2) := Nat.pow_le_pow_right (by decide) e
  simpa only [dyadicEnergy,Nat.cast_pow,Nat.cast_ofNat] using
    gate_share (pair_zero (pairAt_two n) dyadicWeight) (by positivity) pi_pos
      (dyadic_clock n) (by positivity) l (by positivity) (first_budget h e) a

variable {n d : ℕ}

/-- The same coefficient table works for every origin, all budgets
and the entire range of record lengths up to the displayed period. -/
theorem bipartite_circuits (h : 2 ≤ d) (b : 2*side d ≤ n) (u : n < 8*side d) :
    ∃ p : ℕ, p.Prime ∧ d^(2*quarter d) < p ∧ p ≤ 2*d^(2*quarter d) ∧
      ∃ v : Edge (side d) → ZMod p,
        let H := model (bipartiteEnergy b v)
        let T := p*stride (side d)
        ‖H.val‖ ≤ 1 ∧ Function.Periodic (unitaryEvolution H.val) T ∧
        (∀ t, DiagonalSynthesis.Realizes (side d * side d) (unitaryEvolution H.val t)) ∧
        (∀ (s : ℕ) (a L : ℝ), L ≤ T →
          volume.real (visitSet H s (1/10) ∩ Icc a (a+L)) ≤ netBudget n s * stride (side d)) ∧
        ∀ s : ℕ, s ≤ side d * side d /4096 → ∀ a : ℝ,
          visitFraction H s (1/10) a (a+T) ≤ 1/(d:ℝ)^quarter d := by
  obtain ⟨p,hp,l,r,v,t⟩ := sized_table h
  have z : bipartiteEnergy b v (fun _ => false) = 0 :=
    pair_zero (edgeAt_two b) (weight v)
  have sp := side_pos h
  have sep (k : ℕ) (kl : 0 < k) (ku : k < p) :=
    bipartite_clock b sp hp.pos v k (t k kl ku)
  refine ⟨p,hp,l,r,v,model_bound zero_le_one (bipartite_bound b sp hp.pos v),?_,?_,
    fun s a L => gate_duration z hp.pos (stride_pos sp).le sep s le_rfl a L,
    fun s hs a => ?_⟩
  · intro y
    rw [evolution,evolution]
    exact congrArg Matrix.diagonal (funext fun x => bipartite_period b sp hp.pos v x y)
  · intro y
    simpa only [bipartiteEnergy,Fintype.card_prod,Fintype.card_fin] using
      pair_synthesis (edgeAt_two b) (weight v) y
  have count : netBudget n s * d^quarter d ≤ p := by
    apply (Nat.mul_le_mul_right _ (quadratic_budget h u hs)).trans
    rw [← pow_add,← two_mul]
    exact l.le
  simpa only [Nat.cast_pow] using
    gate_share z hp.pos (stride_pos sp) sep hp.pos le_rfl (by positivity) count a

/-- For every register width n = r+128, a sum of commuting pair
terms has norm at most one and a proved period. Circuits with at most
floor(n²/262144) arbitrary two-qubit gates fit at error 1/10 during
at most 2^(-floor(n²/256)) of every such period. Exact synthesis up
to global phase takes at most n² gates throughout the orbit. -/
theorem quadratic_circuit_family (r : ℕ) :
    let n := r+128
    let d := size n
    ∃ p : ℕ, p.Prime ∧ d^(2*quarter d) < p ∧ p ≤ 2*d^(2*quarter d) ∧
      ∃ v : Edge (side d) → ZMod p,
        let H := model (bipartiteEnergy (sizes (n := n) (by omega)).2.1 v)
        let T := p*stride (side d)
        0 < T ∧ ‖H.val‖ ≤ 1 ∧ Function.Periodic (unitaryEvolution H.val) T ∧
        (∀ t, DiagonalSynthesis.Realizes (n^2) (unitaryEvolution H.val t)) ∧
        ∀ a : ℝ, visitFraction H (n^2/262144) (1/10) a (a+T) ≤ 1/(2:ℝ)^(n^2/256) := by
  let n := r+128
  have h : 128 ≤ n := by unfold n; omega
  obtain ⟨hd,b,u⟩ := sizes h
  obtain ⟨p,hp,l,g,v,norm,per,syn,_,small⟩ := bipartite_circuits hd b u
  obtain ⟨low,scale,high⟩ := budget_sizes h
  refine ⟨p,hp,l,g,v,mul_pos (Nat.cast_pos.mpr hp.pos) (stride_pos (side_pos hd)),
    norm,per,fun t => ?_,fun a => ?_⟩
  · obtain ⟨z,hz,C,hC,eq⟩ := syn t
    exact ⟨z,hz,C,hC.trans high,eq⟩
  have e : (2:ℕ)^(n^2/256) ≤ (size n)^quarter (size n) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) scale).trans (Nat.pow_le_pow_left hd _)
  exact (small _ low a).trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast e))

#print axioms dyadic_circuits
#print axioms dyadic_scales
#print axioms bipartite_circuits
#print axioms quadratic_circuit_family

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing
