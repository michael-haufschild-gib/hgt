import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LocalAction.GeneratorNet
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.RobustReflection

/-! # Spectral signs accessible to any bounded local Hamiltonian -/
open Matrix Finset
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.LocalAction
noncomputable section

/-- The signs lying within 1/19 of some translated Pauli path evolution
whose integrated coefficient vector has Euclidean norm at most B. -/
def reachableSigns {n d : ℕ} (e : (Fin (n+2)→Bool)≃Fin (d+1)) (V W : unitary (Reg (n+2)))
    (B : ℝ) : Finset (Fin d→Bool) :=
  univ.filter fun x => ∃ u : PathShell n, ‖u‖ ≤ B ∧ ∃ z : ℂ, ‖z‖=1 ∧
    ‖anchoredSpectralBooleanReflection e V x-z • (W.val*unitaryEvolution (pathHamiltonian u) 1)‖ ≤ 1/19

/-- The same bound holds in every energy basis and after every initial
unitary. One quarter-net point covers at most one translated anchored sign. -/
theorem reachableSigns_card {n d : ℕ} (e : (Fin (n+2)→Bool)≃Fin (d+1)) (V W : unitary (Reg (n+2)))
    {B : ℝ} (hB : 0 ≤ B) :
    let m := Fintype.card (PathLabel n)
    ((reachableSigns e V W B).card:ℝ) ≤ (1+8*B*Real.sqrt m)^m := by
  intro m
  obtain ⟨A,hA,hcov⟩ := generator_net n hB
  let S := reachableSigns e V W B
  let F := A.image (fun X => W.val*X)
  have hc : S.card ≤ A.card := by
    by_contra! h
    have hcard : F.card < Fintype.card S := (card_image_le.trans_lt h).trans_eq (Fintype.card_coe _).symm
    obtain ⟨x,hfar⟩ := exists_projectively_far_from_small_net
      (fun y : S => anchoredSpectralBooleanReflection e V y.val) (Real.sqrt 2) (1/3)
      (fun hxy z hz => spectral_reflection_sqrt_two_separation e V (fun h => hxy (Subtype.ext h)) z hz)
      (by rw [Real.lt_sqrt (by norm_num)]; norm_num) F hcard
    obtain ⟨u,hu,z,hz,hfit⟩ := (mem_filter.mp x.property).2
    obtain ⟨X,hX,hnear⟩ := hcov u 1 (by simpa only [abs_one,one_mul] using hu)
    have hb := hfar _ (mem_image_of_mem (fun X => W.val*X) hX) z hz
    have hd : ‖z • (W.val*unitaryEvolution (pathHamiltonian u) 1)-z • (W.val*X)‖ ≤ 1/4 := by
      rw [←smul_sub,←Matrix.mul_sub,norm_smul,hz,one_mul,CStarRing.norm_mem_unitary_mul _ W.2]
      exact hnear
    linarith only [hb,hfit,hd,norm_sub_le_norm_sub_add_norm_sub (anchoredSpectralBooleanReflection e V x.val)
      (z • (W.val*unitaryEvolution (pathHamiltonian u) 1)) (z • (W.val*X))]
  exact (Nat.cast_le.mpr hc).trans hA

#print axioms reachableSigns_card
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.LocalAction
