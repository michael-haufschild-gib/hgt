import GaloisForLFunctions.HTGeometry.UniformObservations.ScalarSymmetry

/-!
# A scalar symmetry has only two possible actions on the ordered law

The transformations considered here act on the entire complex vector
space. They need not map coordinate probes to coordinate probes.
The return scalar forces the metric and the cube. Transporting the
ordered law through a linear change of coordinates now yields a rule
passing the rigidity tests, hence one global order or its reverse.
-/

open Matrix
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Intrinsic

open Reality

section Matrices

open Order
universe u v
variable {X Y : Type u} {U W : Type v}
    [Fintype X] [Fintype Y] [Fintype U] [Fintype W]

/-- The cubic alone controls any linear equivalence between rectangles. -/
theorem cube_rigidity (e : Space X Y ≃ₗ[ℂ] Space U W)
    (p : ∀ A, cube (e A) = e (cube A)) :
    (∀ A B C, triple (e A) (e B) (e C) = e (triple A B C)) ∨
    (∀ A B C, triple (e A) (e B) (e C) = e (triple C B A)) := by
  let T : Law X Y := fun A B C => e.symm (triple (e A) (e B) (e C))
  have s : Superposes T := by
    constructor
    · intro A B C D
      simp only [T,e.map_add,standard.addL,e.symm.map_add]
    · intro A B C D
      simp only [T,e.map_add,standard.addM,e.symm.map_add]
    · intro A B C D
      simp only [T,e.map_add,standard.addR,e.symm.map_add]
    · intro r A B C
      simp only [T,e.map_smul,standard.scaleL,e.symm.map_smul]
    · intro r A B C
      simp only [T,e.map_smul,standard.scaleM,e.symm.map_smul]
    · intro r A B C
      simp only [T,e.map_smul,standard.scaleR,e.symm.map_smul]
  have l : Local T := by
    intro a A B C
    simp only [T,left,right,e.apply_symm_apply,triple,Matrix.mul_assoc,and_self]
  have all (A : Space X Y) : response T A = cube A := by
    change e.symm (cube (e A)) = cube A
    rw [p,e.symm_apply_apply]
  have f : Fits T := ⟨s,l,fun _ _ _ _ _ _ _ _ _ => all _⟩
  rcases (classification _).mp f with u|u
  · left
    intro A B C
    exact e.symm_apply_eq.mp (congrFun (congrFun (congrFun u A) B) C)
  · right
    intro A B C
    exact e.symm_apply_eq.mp (congrFun (congrFun (congrFun u A) B) C)

end Matrices

variable {E F : Type*} {N : Set (Set E)} {M : Set (Set F)}
    {m : E → E → E} {n : F → F → F}

def encoding (h : Binary.Responds N m) :
    (E → ℂ) ≃ₗ[ℂ] Matrix h.roles.L h.roles.R ℂ :=
  LinearEquiv.ofBijective
    (show (E → ℂ) →ₗ[ℂ] Matrix h.roles.L h.roles.R ℂ from
      { toFun := h.matrix, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
    ⟨h.matrix_injective,h.matrix_onto⟩

variable [Fintype E] [Fintype F] (h : Binary.Responds N m) (k : Binary.Responds M n)
    {e : (E → ℂ) ≃ₗ[ℂ] (F → ℂ)}

include h k

theorem order_map (f : Preserves (returned N) (returned M) e) :
    (∀ A B C, contract n (e A) (e B) (e C) = e (contract m A B C)) ∨
    (∀ A B C, contract n (e A) (e B) (e C) = e (contract m C B A)) := by
  let g := (encoding h).symm.trans (e.trans (encoding k))
  have acts (z : E → ℂ) : g (h.matrix z) = k.matrix (e z) :=
    congrArg (fun u => k.matrix (e u)) ((encoding h).symm_apply_apply z)
  have diag (A : Matrix h.roles.L h.roles.R ℂ) : cube (g A) = g (cube A) := by
    obtain ⟨z,rfl⟩ := h.matrix_onto A
    rw [acts,← h.echo_matrix,acts,← k.echo_matrix,f.echo_map ((reality_iff N).mpr h.pairs)]
  rcases cube_rigidity g diag with t|t
  · left
    intro A B C
    have u := t (h.matrix A) (h.matrix B) (h.matrix C)
    rw [acts,acts,acts,← h.contract_matrix,acts,← k.contract_matrix] at u
    exact k.matrix_injective u
  · right
    intro A B C
    have u := t (h.matrix A) (h.matrix B) (h.matrix C)
    rw [acts,acts,acts,← h.contract_matrix,acts,← k.contract_matrix] at u
    exact k.matrix_injective u

theorem symmetry_iff (e : (E → ℂ) ≃ₗ[ℂ] (F → ℂ)) :
    Preserves (returned N) (returned M) e ↔
    (∀ z w, overlap (e z) (e w) = overlap z w) ∧
    ((∀ A B C, contract n (e A) (e B) (e C) = e (contract m A B C)) ∨
     (∀ A B C, contract n (e A) (e B) (e C) = e (contract m C B A))) := by
  refine ⟨fun f => ⟨f.isometry ((reality_iff N).mpr h.pairs),order_map h k f⟩,?_⟩
  rintro ⟨u,t⟩ z
  have diag : echo M (e z) = e (echo N z) := by
    rw [← k.contract_diag,← h.contract_diag]
    exact t.elim (fun b => b z z z) (fun b => b z z z)
  change overlap (echo M (e z)) (e z) = overlap (echo N z) z
  rw [diag,u]

#print axioms cube_rigidity
#print axioms order_map
#print axioms symmetry_iff

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Intrinsic
