import GaloisForLFunctions.HTGeometry.UniformObservations.ReturnRange
import GaloisForLFunctions.HTGeometry.UniformObservations.ScalarSymmetry

/-!
# Both endpoint sizes from the range of the scalar

The sharp constant compares the square of the inferred inner product
with the original scalar. It gives the smaller size. The complex dimension
then fixes the larger. The test itself mentions no basis or matrix.
-/

open Finset Complex
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Intrinsic

open Polar
open Reality (reality_iff)

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def Controls (R : V → ℂ) (n : ℕ) : Prop :=
  ∃ H, FitsMetric R H ∧ ∀ z, (H z z).re ^ 2 ≤ (n : ℝ) * (R z).re

/-- The two sizes in increasing order, including equality. -/
def Sides (R : V → ℂ) (a b : ℕ) : Prop :=
  IsLeast {n | Controls R n} a ∧ a*b = Module.finrank ℂ V

theorem Preserves.controls {R : V → ℂ} {S : W → ℂ} {e : V ≃ₗ[ℂ] W}
    (f : Preserves R S e) {n : ℕ} (c : Controls S n) : Controls R n := by
  obtain ⟨H,h,g⟩ := c
  refine ⟨_,f.metric_pull h,fun z => ?_⟩
  rw [← f z]
  exact g (e z)

theorem Preserves.sides {R : V → ℂ} {S : W → ℂ} {e : V ≃ₗ[ℂ] W}
    (f : Preserves R S e) (a b : ℕ) : Sides R a b ↔ Sides S a b := by
  have eq : {n | Controls R n} = {n | Controls S n} :=
    Set.ext fun _ => ⟨f.inverse.controls,f.controls⟩
  rw [Sides,Sides,eq,e.finrank_eq]

variable {E : Type*} {N : Set (Set E)} {m : E → E → E}

scoped instance left_inhabited [Nonempty E] (s : Roles N) : Nonempty s.L :=
  ⟨s.row (Classical.arbitrary E)⟩

scoped instance right_inhabited [Nonempty E] (s : Roles N) : Nonempty s.R :=
  ⟨s.col (Classical.arbitrary E)⟩

variable [Fintype E] (h : Binary.Responds N m)

theorem weight_matrix (z : E → ℂ) : weight (h.matrix z) = mass z := by
  rw [weight,← Fintype.sum_prod_type (fun t : h.roles.L × h.roles.R =>
    normSq (h.matrix z t.1 t.2)),mass]
  symm
  exact Fintype.sum_equiv h.chart _ _ (fun x => by rw [h.chart_eq,h.matrix_at])

theorem sizes_product : Fintype.card h.roles.L * Fintype.card h.roles.R = Fintype.card E := by
  rw [← Fintype.card_prod,Fintype.card_congr h.chart]

/-- The vector attaining the lower endpoint can be chosen with both
mass and scalar equal to the smaller dimension. -/
theorem realizes_size :
    ∃ z, mass z = (min (Fintype.card h.roles.L) (Fintype.card h.roles.R) : ℕ) ∧
      (returned N z).re = (min (Fintype.card h.roles.L) (Fintype.card h.roles.R) : ℕ) := by
  obtain ⟨A,r,s⟩ := attained h.roles.L h.roles.R
  obtain ⟨z,rfl⟩ := h.matrix_onto A
  exact ⟨z,(weight_matrix h z).symm.trans r,by rwa [as_trace h]⟩

variable [Nonempty E]

theorem least_size : IsLeast {n | Controls (returned N) n}
    (min (Fintype.card h.roles.L) (Fintype.card h.roles.R)) := by
  have real := (reality_iff N).mpr h.pairs
  constructor
  · refine ⟨overlap,overlap_fits real,fun z => ?_⟩
    rw [overlap_self,ofReal_re,as_trace h,← weight_matrix h]
    exact lower_min _
  rintro n ⟨H,f,b⟩
  obtain rfl := (metric_iff real).mp f
  obtain ⟨z,u,v⟩ := realizes_size h
  have bound := b z
  rw [overlap_self,ofReal_re,u,v,pow_two] at bound
  have pos : 0 < (min (Fintype.card h.roles.L) (Fintype.card h.roles.R) : ℕ) :=
    lt_min Fintype.card_pos Fintype.card_pos
  exact Nat.cast_le.mp ((mul_le_mul_iff_left₀ (Nat.cast_pos.mpr pos : (0 : ℝ) < _)).mp bound)

theorem sides_iff (a b : ℕ) : Sides (returned N) a b ↔
    a = min (Fintype.card h.roles.L) (Fintype.card h.roles.R) ∧
    b = max (Fintype.card h.roles.L) (Fintype.card h.roles.R) := by
  rw [Sides,Module.finrank_pi,← sizes_product h,
    ← min_mul_max (Fintype.card h.roles.L) (Fintype.card h.roles.R)]
  refine ⟨fun ⟨p,q⟩ => ?_,?_⟩
  · have e := p.unique (least_size h)
    rw [e] at q
    exact ⟨e,Nat.eq_of_mul_eq_mul_left (lt_min Fintype.card_pos Fintype.card_pos) q⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨least_size h,rfl⟩

include h in
theorem unique_sizes : ∃! t : ℕ × ℕ, Sides (returned N) t.1 t.2 := by
  refine ⟨(_, _),(sides_iff h _ _).mpr ⟨rfl,rfl⟩,fun t p => ?_⟩
  exact Prod.ext ((sides_iff h _ _).mp p).1 ((sides_iff h _ _).mp p).2

theorem Sides.orient {a b : ℕ} (s : Sides (returned N) a b) :
    (a = Fintype.card h.roles.L ∧ b = Fintype.card h.roles.R) ∨
    (b = Fintype.card h.roles.L ∧ a = Fintype.card h.roles.R) := by
  obtain ⟨rfl,rfl⟩ := (sides_iff h _ _).mp s
  rcases le_total (Fintype.card h.roles.L) (Fintype.card h.roles.R) with r|r
  · exact .inl ⟨min_eq_left r,max_eq_right r⟩
  exact .inr ⟨max_eq_left r,min_eq_right r⟩

#print axioms Preserves.sides
#print axioms realizes_size
#print axioms least_size
#print axioms sides_iff
#print axioms unique_sizes
#print axioms Sides.orient

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Intrinsic
