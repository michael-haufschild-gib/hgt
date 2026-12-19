import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing.CalibratedGraph

/-!
# First projective return of the calibrated clock

The lift of each residue adds one turn at each clock step per
occupied edge. The calibration configuration itself forces an
exact projective return to be an integer number of clock steps.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing

open Finset Real

variable {N n p : ℕ}

private theorem step_identity (a : 2 ≤ N) (b : 2*N ≤ n) (hp : 0 < p)
    (v : Edge N → ZMod p) (x : Fin n → Bool) :
    ∃ m : ℕ, step N * calibrated a b v x =
      stride N * bipartiteEnergy b v x + m*(2*π) := by
  let extra : Option (Edge N) → ℝ
    | none => 0
    | some e => stride N * (if edgeAt b e ⊆ active x then weight v e else 0)
  let A := fun e => graph a b e ⊆ active x
  letI : DecidablePred A := fun e => inferInstanceAs (Decidable (graph a b e ⊆ active x))
  have val (e : Option (Edge N)) :
      step N * (if graph a b e ⊆ active x then liftedWeight v e else 0) =
        extra e + (if A e then (1:ℝ) else 0)*(2*π) := by
    have d := denominator_pos N
    have l : 0 < N := by omega
    cases e with
    | none =>
      simp only [A,extra,liftedWeight,step,zero_add]
      split
      · field_simp
      simp
    | some e =>
      simp only [A,graph,extra,liftedWeight,step,stride,weight]
      split
      · field_simp
        ring
      simp
  refine ⟨(univ.filter A).card,?_⟩
  rw [calibrated,pairEnergy,mul_sum]
  simp_rw [val]
  rw [sum_add_distrib,← sum_mul,sum_boole,Fintype.sum_option extra,
    bipartiteEnergy,pairEnergy,mul_sum]
  simp only [extra,zero_add]

theorem calibrated_clock (a : 2 ≤ N) (b : 2*N ≤ n) (hp : 0 < p)
    (v : Edge N → ZMod p) (k : ℕ)
    (g : ∃ i, ∃ S : Finset (Fin N), Middle (∑ j ∈ S, (k : ZMod p) * v (i,j))) :
    ∃ x, cos (k*step N*calibrated a b v x) ≤ 0 := by
  obtain ⟨x,h⟩ := bipartite_clock b (by omega) hp v k g
  obtain ⟨m,e⟩ := step_identity a b hp v x
  refine ⟨x,?_⟩
  rw [mul_assoc,e,mul_add,← mul_assoc,← mul_assoc,← Nat.cast_mul,cos_add_nat_mul_two_pi]
  exact h

theorem calibrated_period (a : 2 ≤ N) (b : 2*N ≤ n) (hp : 0 < p)
    (v : Edge N → ZMod p) (x : Fin n → Bool) (t : ℝ) :
    phase (calibrated a b v x) (t+p*step N) = phase (calibrated a b v x) t := by
  apply pair_period (graph a b)
  have d := denominator_pos N
  intro e
  cases e with
  | none =>
    refine ⟨p,?_⟩
    rw [liftedWeight,step]
    field_simp
  | some e =>
    refine ⟨p+(v e).val,?_⟩
    rw [liftedWeight,step,Nat.cast_add]
    field_simp

private theorem clock_step_of_one {D t : ℝ} (d : 0 < D) (h : 0 < t)
    (e : cos (t*(1/D)) = 1) :
    ∃ k : ℕ, 0 < k ∧ t = k*(2*π*D) := by
  obtain ⟨z,g⟩ := (cos_eq_one_iff _).mp e
  have a : 0 < (z:ℝ)*(2*π) := g.symm ▸ (by positivity : 0 < t*(1/D))
  have u : 0 < (z:ℝ) := by
    by_contra! r
    exact a.not_ge (mul_nonpos_of_nonpos_of_nonneg r (by positivity))
  have pos : 0 < z := Int.cast_pos.mp u
  have v : (z.toNat:ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg pos.le
  refine ⟨z.toNat,by omega,?_⟩
  rw [v,← mul_assoc,g]
  field_simp

/-- No earlier projective period can be hidden in the chosen period. -/
theorem first_return (a : 2 ≤ N) (b : 2*N ≤ n) (v : Edge N → ZMod p)
    (sep : ∀ k : ℕ, 0 < k → k < p → ∃ x, cos (k*step N*calibrated a b v x) ≤ 0)
    {t : ℝ} (h : 0 < t) (lt : t < p*step N) :
    ¬ ∃ z : ℂ, ∀ x, phase (calibrated a b v x) t = z := by
  rintro ⟨z,e⟩
  have z0 := e (fun _ => false)
  rw [calibrated,pair_zero (graph_two a b),phase_zero] at z0
  have one (x) : cos (t*calibrated a b v x) = 1 := by
    have u := phase_chord (calibrated a b v x) 0 t
    rw [zero_add,e,show phase (calibrated a b v x) 0 = 1 by simp [phase],← z0,sub_self,
      norm_zero,zero_pow (by decide : 2 ≠ 0)] at u
    linarith only [u]
  obtain ⟨x,s⟩ := calibration a b v
  obtain ⟨k,kl,g⟩ := clock_step_of_one (denominator_pos N) h (s ▸ one x)
  have val : t = k*step N := g
  rw [val] at lt
  have ku : k < p := Nat.cast_lt.mp ((mul_lt_mul_iff_of_pos_right (step_pos N)).mp lt)
  obtain ⟨y,r⟩ := sep k kl ku
  rw [← val,one] at r
  exact one_pos.not_ge r

#print axioms calibrated_clock
#print axioms calibrated_period
#print axioms first_return

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing
