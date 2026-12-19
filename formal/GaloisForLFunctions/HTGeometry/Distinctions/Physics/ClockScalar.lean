import GaloisForLFunctions.HTGeometry.Distinctions.Physics.ComparableCircuits
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.GridScalar
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing.ClockGrid

/-!
# Reading an entire projective orbit from one completed scalar

One integer-ratio population at one order identifies the calibrated
orbit against arbitrary competing real tables. One nonzero rescaling of
time accounts for all dates and all gate budgets simultaneously.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing

open Scalar SharpOccupation Set Real
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {n N p : ℕ}

private theorem shift_cost {U : Register n} {z : ℂ} (h : ‖z‖ = 1) (ε : ℝ) (s : ℕ) :
    HasProjectiveCircuitApproximation n ε s U →
      HasProjectiveCircuitApproximation n ε s (z • U) := by
  rintro ⟨w,r,C,k,q⟩
  refine ⟨z*w,by rw [norm_mul,h,r,mul_one],C,k,?_⟩
  rw [mul_smul,← smul_sub,norm_smul,h,one_mul]
  exact q

theorem phase_cost (U : Register n) {z : ℂ} (h : ‖z‖ = 1) (ε : ℝ) (s : ℕ) :
    HasProjectiveCircuitApproximation n ε s (z • U) ↔
      HasProjectiveCircuitApproximation n ε s U := by
  refine ⟨fun r => ?_,shift_cost h _ _⟩
  have a := shift_cost (show ‖conj z‖ = 1 by rw [Complex.norm_conj,h]) ε s r
  rwa [smul_smul,mul_comm (conj z),Complex.mul_conj,Complex.normSq_eq_norm_sq,h,
    one_pow,Complex.ofReal_one,one_smul] at a

private theorem change_units {E F : (Fin n → Bool) → ℝ} {c r : ℝ}
    (e : ∀ x, F x = c + r*E x) (t : ℝ) :
    unitaryEvolution (model F).val t =
      phase c t • unitaryEvolution (model E).val (r*t) := by
  rw [evolution,evolution]
  apply Matrix.ext
  intro x y
  by_cases h : x = y
  · subst y
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,
      e,phase,phase,phase,← Complex.exp_add]
    push_cast
    congr 1
    ring
  simp [Matrix.diagonal,h]

/-- The same change of clock applies to the full unitary and to
the projective circuit criterion at every budget and accuracy. -/
def SameOrbit (E F : (Fin n → Bool) → ℝ) :=
  ∃ c r : ℝ, r ≠ 0 ∧ ∀ t : ℝ,
    unitaryEvolution (model F).val t =
      phase c t • unitaryEvolution (model E).val (r*t) ∧
    ∀ ε s, HasProjectiveCircuitApproximation n ε s (unitaryEvolution (model F).val t) ↔
      HasProjectiveCircuitApproximation n ε s (unitaryEvolution (model E).val (r*t))

theorem orbit_of_scale {E F : (Fin n → Bool) → ℝ} (h : SameScale E F) :
    SameOrbit E F := by
  obtain ⟨c,r,g,e⟩ := h
  refine ⟨c,r,g,fun t => ⟨change_units e t,fun ε s => ?_⟩⟩
  rw [change_units e]
  exact phase_cost _ (phase_norm _ _) _ _

/-- A single preparation, followed by a single completed moment,
determines all projective circuit costs, up to time units and orientation. -/
def ReadsOrbit (E : (Fin n → Bool) → ℝ) (m : ℕ) :=
  ∃ v : (Fin n → Bool) → ℕ, (∀ x, 0 < v x) ∧
    let w := normalize (fun x => (v x:ℝ))
    Preparation w ∧ ∀ F, (SameLimit E F w m ↔ SameScale E F) ∧
      (SameLimit E F w m → SameOrbit E F)

private theorem reads_grid (L : ℕ) (h : 0 < L) (u : (Fin n → Bool) → Fin (L+1))
    (c r : ℝ) : ReadsOrbit (fun x => c + r*(u x).val) L := by
  cases L with
  | zero => omega
  | succ m =>
    obtain ⟨v,g,a,k⟩ := grid_scalar (Fin n → Bool) m
    exact ⟨v,g,a,fun F => ⟨k u c r F,fun e => orbit_of_scale ((k u c r F).mp e)⟩⟩

theorem reads_clock (a : 2 ≤ N) (b : 2*N ≤ n) (hp : 0 < p) (v : Edge N → ZMod p) :
    ReadsOrbit (calibrated a b v) (clockOrder N p) := by
  obtain ⟨u,r⟩ := clock_grid a b hp v
  rw [r]
  exact reads_grid _ (clockOrder_pos _ hp) u _ _

/-- An unconditional family of identifiable quadratic-cost clocks.
The scalar order equals the first projective period divided by 2π. -/
theorem read_calibrated_family (r : ℕ) :
    let n := r+128
    let d := size n
    let N := side d
    let a := side_two (sizes (n := n) (by omega)).1
    let b := (sizes (n := n) (by omega)).2.1
    ∃ p : ℕ, p.Prime ∧ d^(2*quarter d) < p ∧ p ≤ 2*d^(2*quarter d) ∧
      ∃ v : Edge N → ZMod p,
        let E := calibrated a b v
        let H := model E
        let T := 2*π*clockOrder N p
        ReadsOrbit E (clockOrder N p) ∧ ‖H.val‖ ≤ 1 ∧
        (∀ e, 1/denominator N ≤ liftedWeight v e ∧ liftedWeight v e < 2/denominator N) ∧
        0 < T ∧ Function.Periodic (unitaryEvolution H.val) T ∧
        (∀ t ∈ Ioo 0 T, ∀ z : ℂ, unitaryEvolution H.val t ≠ z • (1 : Register n)) ∧
        (∀ t, DiagonalSynthesis.Realizes (N*N+1) (unitaryEvolution H.val t)) ∧
        ∀ u : ℝ, visitFraction H (n^2/262144) (1/10) u (u+T) ≤ 1/(2:ℝ)^(n^2/256) := by
  obtain ⟨p,hp,l,g,v,_,_,weights,_,_,bound,pos,period,first,syn,_,typical⟩ :=
    calibrated_circuit_family r
  refine ⟨p,hp,l,g,v,reads_clock _ _ hp.pos v,bound,weights,?_⟩
  simpa only [clock_period] using And.intro pos
    (And.intro period (And.intro first (And.intro syn typical)))

#print axioms phase_cost
#print axioms orbit_of_scale
#print axioms reads_clock
#print axioms read_calibrated_family

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing
