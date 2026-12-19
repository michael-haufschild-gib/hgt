import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing.Bipartite

/-!
# Comparable couplings on a simple graph

Add a calibration edge between the first two left vertices.
All coefficients now lie in an interval of ratio two. The extra
edge is isolated by the configuration containing only its endpoints.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing

open Finset Real

variable {N n p : ℕ}

def extraPair (h : 2 ≤ n) : Finset (Fin n) := {⟨0,by omega⟩,⟨1,by omega⟩}

/-- The bipartite edges and the additional left edge. -/
def graph (a : 2 ≤ N) (b : 2*N ≤ n) : Option (Edge N) → Finset (Fin n)
  | none => extraPair (by omega)
  | some e => edgeAt b e

theorem graph_two (a : 2 ≤ N) (b : 2*N ≤ n) (e : Option (Edge N)) :
    (graph a b e).card = 2 := by
  cases e with
  | none => exact card_pair (by simp [Fin.ext_iff])
  | some e => exact edgeAt_two b e

private theorem outside (a : 2 ≤ N) (b : 2*N ≤ n) (e : Edge N) :
    ¬graph a b (some e) ⊆ graph a b none := by
  intro sub
  have h : right b e.2 ∈ graph a b none := sub (by simp [graph,edgeAt])
  simp only [graph,extraPair,mem_insert,mem_singleton,Fin.ext_iff,right] at h
  omega

theorem graph_injective (a : 2 ≤ N) (b : 2*N ≤ n) : Function.Injective (graph a b) := by
  intro e f h
  cases e <;> cases f
  · rfl
  · exact (outside a b _ h.ge).elim
  · exact (outside a b _ h.le).elim
  rename_i e f
  change edgeAt b e = edgeAt b f at h
  have l : left b e.1 ∈ edgeAt b f := by rw [← h]; simp [edgeAt]
  have r : right b e.2 ∈ edgeAt b f := by rw [← h]; simp [edgeAt]
  simp only [edgeAt,mem_insert,mem_singleton,Fin.ext_iff,left,right] at l r
  exact congrArg some (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

/-- One unit of coupling is the reciprocal of this denominator. -/
def denominator (N : ℕ) : ℝ := 2*((N:ℝ)*N+1)

theorem denominator_pos (N : ℕ) : 0 < denominator N := by unfold denominator; positivity

def step (N : ℕ) := 2*π*denominator N

theorem step_pos (N : ℕ) : 0 < step N := mul_pos (by positivity) (denominator_pos _)

/-- Lift the residues into [1,2) before dividing by the common denominator. -/
def liftedWeight (v : Edge N → ZMod p) : Option (Edge N) → ℝ
  | none => 1/denominator N
  | some e => (1 + ((v e).val : ℝ)/p)/denominator N

def calibrated (a : 2 ≤ N) (b : 2*N ≤ n) (v : Edge N → ZMod p) :=
  pairEnergy (graph a b) (liftedWeight v)

theorem comparable_weights (hp : 0 < p) (v : Edge N → ZMod p) (e : Option (Edge N)) :
    1/denominator N ≤ liftedWeight v e ∧ liftedWeight v e < 2/denominator N := by
  haveI : NeZero p := ⟨hp.ne'⟩
  cases e with
  | none => exact ⟨le_rfl,div_lt_div_of_pos_right (by norm_num) (denominator_pos N)⟩
  | some e =>
    have t : ((v e).val:ℝ)/p < 1 := (div_lt_one (by positivity)).mpr
      (Nat.cast_lt.mpr (v e).val_lt)
    exact ⟨div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (denominator_pos N).le,div_lt_div_of_pos_right (by linarith only [t]) (denominator_pos N)⟩

theorem calibrated_bound (a : 2 ≤ N) (b : 2*N ≤ n) (hp : 0 < p) (v : Edge N → ZMod p)
    (x : Fin n → Bool) : |calibrated a b v x| ≤ 1 := by
  have l (i) : 0 ≤ liftedWeight v i := (div_nonneg zero_le_one
    (denominator_pos N).le).trans (comparable_weights hp v i).1
  apply (pair_bound (graph a b) l x).trans
  calc
    _ ≤ ∑ _i : Option (Edge N), 2/denominator N :=
      sum_le_sum fun i _ => (comparable_weights hp v i).2.le
    _ = 1 := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_option,Fintype.card_prod,
        Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_one,denominator]
      field_simp

theorem calibration (a : 2 ≤ N) (b : 2*N ≤ n) (v : Edge N → ZMod p) :
    ∃ x, calibrated a b v x = 1/denominator N := by
  let x := fun j => decide (j ∈ graph a b none)
  have h : active x = graph a b none := by ext j; simp [x]
  refine ⟨x,?_⟩
  rw [calibrated,pairEnergy,h,Fintype.sum_option,if_pos (Subset.refl _),
    sum_eq_zero (fun e _ => if_neg (outside a b e)),add_zero]
  rfl

#print axioms graph_injective
#print axioms graph_two
#print axioms comparable_weights
#print axioms calibrated_bound
#print axioms calibration

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing
