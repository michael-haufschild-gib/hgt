import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing.StarReadings
import Mathlib.Tactic.FieldSimp

/-!
# A periodic Hamiltonian from a finite residue table

A single common denominator normalizes the sum of all interactions
to at most one. Clock shifts read the table modulo its prime. An
occupied star in the middle half of a turn separates two dates.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing

open Real Finset

variable {N n p : ℕ}

/-- One clock step, including the normalization by the number of edges. -/
def stride (N : ℕ) : ℝ := 2*π*(N*N : ℝ)

theorem stride_pos (u : 0 < N) : 0 < stride N := by unfold stride; positivity

/-- Every weight is rational, nonnegative and bounded by 1/N². -/
def weight (v : Edge N → ZMod p) (e : Edge N) : ℝ :=
  ((v e).val : ℝ)/(p*(N*N : ℝ))

def bipartiteEnergy (b : 2*N ≤ n) (v : Edge N → ZMod p) := pairEnergy (edgeAt b) (weight v)

theorem bipartite_bound (b : 2*N ≤ n) (h : 0 < N) (a : 0 < p) (v : Edge N → ZMod p)
    (x : Fin n → Bool) : |bipartiteEnergy b v x| ≤ 1 := by
  haveI : NeZero p := ⟨a.ne'⟩
  have l (e) : 0 ≤ weight v e := by unfold weight; positivity
  apply (pair_bound (edgeAt b) l x).trans
  calc
    _ ≤ ∑ _e : Edge N, (p:ℝ)/(p*(N*N : ℝ)) := sum_le_sum fun e _ =>
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (v e).val_lt.le) (by positivity)
    _ = 1 := by
      rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
      field_simp

theorem bipartite_period (b : 2*N ≤ n) (h : 0 < N) (a : 0 < p) (v : Edge N → ZMod p)
    (x : Fin n → Bool) (t : ℝ) :
    phase (bipartiteEnergy b v x) (t+p*stride N) = phase (bipartiteEnergy b v x) t := by
  apply pair_period (edgeAt b)
  refine fun e => ⟨(v e).val,?_⟩
  unfold weight stride
  field_simp

private theorem middle_cos {m : ℕ} (a : 0 < p) (g : Middle (m : ZMod p)) :
    cos ((m:ℝ)*(2*π)/p) ≤ 0 := by
  rw [Middle,ZMod.val_natCast] at g
  have lo : (p:ℝ) ≤ 4*(↑(m%p) : ℝ) := by exact_mod_cast g.1
  have hi : 4*(↑(m%p) : ℝ) ≤ 3*(p:ℝ) := by exact_mod_cast g.2
  have e : (↑(m%p) : ℝ) + p*↑(m/p) = (m:ℝ) := by exact_mod_cast Nat.mod_add_div m p
  have t : (m:ℝ)*(2*π)/p = (↑(m%p) : ℝ)*(2*π)/p + ↑(m/p)*(2*π) := by
    conv_lhs => rw [← e]
    field_simp
  rw [t,cos_add_nat_mul_two_pi]
  apply cos_nonpos_of_pi_div_two_le_of_le
  · rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right lo pi_pos.le]
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hi pi_pos.le]

theorem bipartite_clock (b : 2*N ≤ n) (h : 0 < N) (a : 0 < p) (v : Edge N → ZMod p)
    (k : ℕ) (g : ∃ i, ∃ S : Finset (Fin N), Middle (∑ j ∈ S, (k : ZMod p) * v (i,j))) :
    ∃ x, cos (k*stride N*bipartiteEnergy b v x) ≤ 0 := by
  haveI : NeZero p := ⟨a.ne'⟩
  obtain ⟨i,S,mid⟩ := g
  obtain ⟨x,r⟩ := star_value b (weight v) i S
  let z := ∑ j ∈ S, (v (i,j)).val
  have q : Middle ((k*z:ℕ) : ZMod p) := by
    simp only [z,Nat.cast_mul,Nat.cast_sum,ZMod.natCast_zmod_val,mul_sum]
    exact mid
  have e : bipartiteEnergy b v x = (z:ℝ)/(p*(N*N : ℝ)) := by
    rw [bipartiteEnergy,r]
    simp only [z,Nat.cast_sum,weight,sum_div]
  have t : k*stride N*bipartiteEnergy b v x = ((k*z : ℕ) : ℝ)*(2*π)/p := by
    rw [e,stride,Nat.cast_mul]
    field_simp
  exact ⟨x,t.symm ▸ middle_cos a q⟩

#print axioms bipartite_bound
#print axioms bipartite_period
#print axioms bipartite_clock

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing
