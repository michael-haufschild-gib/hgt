import GaloisForLFunctions.HTGeometry.UniformObservations.ReferenceReturn

/-!
# Reading the effective frequency space

Each axis contributes one rate unless it has only one point.
Both displayed rates occur among the actual energies, and all energies
are sums of zero, one or both of these rates.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Motion

variable {E : Type*} [Fintype E] {N : Set (Set E)} {m : E → E → E}
    (h : Binary.Responds N m)

def visible (a b : ℝ) : Fin 2 → ℝ :=
  ![if Fintype.card h.roles.L = 1 then 0 else a,
    if Fintype.card h.roles.R = 1 then 0 else b]

theorem visible_pair (l : Fintype.card h.roles.L ≠ 1) (r : Fintype.card h.roles.R ≠ 1)
    (a b : ℝ) : visible h a b = ![a,b] := by
  rw [visible,if_neg l,if_neg r]

theorem visible_zero (a b : ℝ) :
    visible h a b 0 = if Fintype.card h.roles.L = 1 then 0 else a := rfl

theorem visible_one (a b : ℝ) :
    visible h a b 1 = if Fintype.card h.roles.R = 1 then 0 else b := rfl

theorem realized (o : E) (a b : ℝ) :
    Set.range (visible h a b) ⊆ Set.range (energy h o a b) := by
  have all : ∀ i : Fin 2, visible h a b i ∈ Set.range (energy h o a b) := by
    rw [Fin.forall_fin_two]
    constructor
    · rw [visible_zero]
      split
      · exact ⟨o,energy_self h o a b⟩
      · next l =>
        obtain ⟨x,n⟩ := (change_iff h.roles.row_onto o).mpr l
        exact ⟨m x o,by rw [energy,row_mix h,col_mix h,if_neg n,if_pos rfl,add_zero]⟩
    rw [visible_one]
    split
    · exact ⟨o,energy_self h o a b⟩
    · next r =>
      obtain ⟨x,n⟩ := (change_iff h.roles.col_onto o).mpr r
      exact ⟨m o x,by rw [energy,row_mix h,col_mix h,if_neg n,if_pos rfl,zero_add]⟩
  rintro _ ⟨i,rfl⟩
  exact all i

theorem rate_space (o : E) (a b : ℝ) :
    Submodule.span ℚ (Set.range (energy h o a b)) =
    Submodule.span ℚ (Set.range (visible h a b)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (realized h o a b))
  rintro _ ⟨x,rfl⟩
  rw [energy]
  apply Submodule.add_mem
  · split
    · exact Submodule.zero_mem _
    · next n =>
      have k := (change_iff h.roles.row_onto o).mp ⟨x,n⟩
      exact Submodule.subset_span ⟨0,by rw [visible_zero,if_neg k]⟩
  split
  · exact Submodule.zero_mem _
  · next n =>
    have k := (change_iff h.roles.col_onto o).mp ⟨x,n⟩
    exact Submodule.subset_span ⟨1,by rw [visible_one,if_neg k]⟩

theorem by_two (o : E) (a b t : ℝ) :
    (∀ z, rotation h o a b t z = z) ↔ ∀ i, oscillation t (visible h a b i) = 1 := by
  rw [return_iff,Fin.forall_fin_two,visible_zero,visible_one]
  by_cases l : Fintype.card h.roles.L = 1 <;> by_cases r : Fintype.card h.roles.R = 1 <;>
    simp [l,r,zero_phase]

#print axioms realized
#print axioms rate_space
#print axioms by_two

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Motion
