import GaloisForLFunctions.HTGeometry.UniformObservations.AmplitudeCoordinates
import GaloisForLFunctions.HTGeometry.DecomposableTensorRigidity

/-!
# The critical-horizon Segre cone as the set of maximizers

The equality case in the scalar return bound recovers all tensors
with two factors, including the zero tensor. A nonzero input at
equality determines both factors up to reciprocal scalars. The factors
live on the two equivalence classes reconstructed from the trial data.
-/

open Matrix
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

open GaloisForLFunctions.HTGeometry

variable {E : Type*} [Fintype E] {N : Set (Set E)} {m : E → E → E} {z : E → ℂ}

def Peak (N : Set (Set E)) (z : E → ℂ) : Prop := (returned N z).re = (mass z)^2

namespace Binary.Responds

variable (h : Responds N m)

theorem peak_minor (z : E → ℂ) :
    Peak N z ↔ ∀ i k j l, h.matrix z i j * h.matrix z k l =
      h.matrix z i l * h.matrix z k j := by
  rw [Peak,h.pairs.lossless.maximal_iff]
  constructor
  · intro p i k j l
    let a := h.chart.symm (i,j)
    let b := h.chart.symm (k,l)
    have u : (h.roles.row a,h.roles.col a) = (i,j) := h.chart.apply_symm_apply _
    have v : (h.roles.row b,h.roles.col b) = (k,l) := h.chart.apply_symm_apply _
    rw [← (Prod.mk.inj u).1,← (Prod.mk.inj u).2,← (Prod.mk.inj v).1,← (Prod.mk.inj v).2,
      h.matrix_at,h.matrix_at,h.matrix_mix,h.matrix_mix,← h.signal_eq,p]
  · intro p x y
    have u := p (h.roles.row x) (h.roles.row y) (h.roles.col x) (h.roles.col y)
    rw [h.matrix_at,h.matrix_at,h.matrix_mix,h.matrix_mix,← h.signal_eq] at u
    exact u.symm

theorem peak_iff (z : E → ℂ) :
    Peak N z ↔ ∃ (u : h.roles.L → ℂ) (v : h.roles.R → ℂ),
      h.matrix z = criticalHorizonSegreTensor u v := by
  rw [h.peak_minor]
  constructor
  · intro p
    by_cases e : z = 0
    · subst z
      exact ⟨0,0,h.matrix_zero.trans
        ((criticalHorizonSegreTensor_eq_zero_iff _ _).mpr (.inl rfl)).symm⟩
    obtain ⟨x,n⟩ := Function.ne_iff.mp e
    have nz : h.matrix z (h.roles.row x) (h.roles.col x) ≠ 0 := by rwa [h.matrix_at]
    refine ⟨fun i => h.matrix z i (h.roles.col x),
      fun j => h.matrix z (h.roles.row x) j / h.matrix z (h.roles.row x) (h.roles.col x),?_⟩
    apply Matrix.ext
    intro i j
    rw [criticalHorizonSegreTensor,← mul_div_assoc,eq_div_iff nz]
    exact p _ _ _ _
  · rintro ⟨u,v,e⟩ i k j l
    rw [e]
    exact sub_eq_zero.mp (criticalHorizonSegreTensor_twoByTwoMinor_eq_zero u v i k j l)

theorem peak_lines (nz : z ≠ 0) (p : Peak N z) :
    ∃ (u : h.roles.L → ℂ) (v : h.roles.R → ℂ), u ≠ 0 ∧ v ≠ 0 ∧
      h.matrix z = criticalHorizonSegreTensor u v ∧
      ∀ u' v', h.matrix z = criticalHorizonSegreTensor u' v' →
        ∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ α * β = 1 ∧
          (∀ i, u i = α * u' i) ∧ ∀ j, v j = β * v' j := by
  obtain ⟨u,v,e⟩ := (h.peak_iff _).mp p
  have notZero : ¬ (u = 0 ∨ v = 0) := fun n =>
    nz (h.matrix_injective (e.trans
      (((criticalHorizonSegreTensor_eq_zero_iff _ _).mpr n).trans h.matrix_zero.symm)))
  obtain ⟨a,b⟩ := not_or.mp notZero
  exact ⟨u,v,a,b,e,fun _ _ q => criticalHorizonSegreTensor_eq_rigidity a b (e.symm.trans q)⟩

end Binary.Responds

/-- A criterion with no prior coordinates in the input. Existence of
a nonzero maximizer is witnessed by each coordinate indicator. -/
theorem scalar_reconstruction (o : E) (c : Counts N)
    (s : (returned N (radial N o (-1))).re = (Fintype.card E : ℝ)^2) :
    ∃ (m : E → E → E) (h : Binary.Responds N m),
      (∀ g, Binary.Responds N g → g = m ∨ g = Binary.reverse m) ∧
      (∀ x y z, m (m x y) z = m x z ∧ m x (m y z) = m x z) ∧
      (∀ a, FreeAt N a) ∧
      (∀ z, h.matrix (echo N z) = cube (h.matrix z)) ∧
      ∀ z, Peak N z ↔ ∃ u v, h.matrix z = criticalHorizonSegreTensor u v := by
  obtain ⟨m,h⟩ := (c.pairs.signs_decide o).mp s
  exact ⟨m,h,fun _ => h.classification,h.collapse,h.free,h.echo_matrix,h.peak_iff⟩

#print axioms Binary.Responds.peak_minor
#print axioms Binary.Responds.peak_iff
#print axioms Binary.Responds.peak_lines
#print axioms scalar_reconstruction

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
