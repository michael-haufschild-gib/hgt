import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.DenseResonances.Detuning

/-! # Resolving sums of bounded energy charges on a common grid -/

open Finset Set
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.MatchedCharges.LocalResponses
noncomputable section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- A single label resolves each of the selected charge sums at the
same precision. Every energy subset in the family has size q. -/
theorem common_grid (x : J → I → ℝ) (hx : ∀ j i, |x j i|≤1) (q w : ℕ) :
    let F := (univ : Finset I).powersetCard q
    ∃ label : Finset I → Fin ((2*w*q+1)^Fintype.card J),
      ∀ S∈F, ∀ T∈F, label S=label T → ∀ j,
        |(w:ℝ)*((∑ i ∈ S, x j i)-(∑ i ∈ T, x j i))|≤1 := by
  classical
  intro F
  let a (j : J) (S : Finset I) := ∑ i ∈ S, x j i
  have hsum (j : J) (S : Finset I) (hS : S∈F) : a j S∈Icc (-(q:ℝ)) q := by
    have hn : S.card=q := (mem_powersetCard.mp hS).2
    have hu := (abs_sum_le_sum_abs (f:=x j) (s:=S)).trans
      (sum_le_sum fun i (_ : i∈S) => hx j i)
    simp only [sum_const,nsmul_eq_mul,mul_one,hn] at hu
    exact abs_le.mp hu
  have hcard : ⌊(w:ℝ)*((q:ℝ)-(-q))⌋₊=2*w*q := by
    rw [show (w:ℝ)*((q:ℝ)-(-q))=((2*w*q:ℕ):ℝ) by push_cast; ring,Nat.floor_natCast]
  have hbin (j : J) : ∃ g : Finset I → Fin (2*w*q+1), ∀ S∈F, ∀ T∈F,
      g S=g T → |(w:ℝ)*(a j S-a j T)|≤1 := by
    rw [←hcard]
    exact DenseResonances.frequency_bins F (a j) (-(q:ℝ)) q (w:ℝ) (Nat.cast_nonneg _) (hsum j)
  choose b hb using hbin
  let e : (J → Fin (2*w*q+1)) ≃ Fin ((2*w*q+1)^Fintype.card J) :=
    (Fintype.equivFin (J → Fin (2*w*q+1))).trans
    (finCongr (by simp only [Fintype.card_fun,Fintype.card_fin]))
  refine ⟨fun S => e (fun j => b j S),?_⟩
  intro S hS T hT he j
  exact hb j S hS T hT (congrFun (e.injective he) j)

#print axioms common_grid
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.MatchedCharges.LocalResponses
