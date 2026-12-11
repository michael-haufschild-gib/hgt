import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.SeparablePhases.Interaction
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.WeakBonds.SeparableShifts.NormalForm
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.WeakBonds.SeparableShifts.EdgeTable
import GaloisForLFunctions.HTGeometry.FiniteHorizonCStarPerturbationLaw
import GaloisForLFunctions.HTGeometry.SpectralObservedOrbitDimension

/-! # A physical finite-window compiler for a dephased nine-term seam -/

namespace GaloisForLFunctions.HTGeometry.WeakBonds.SeparableShifts
noncomputable section
open _root_.Matrix SeparablePhases DiagonalSynthesis DiagonalSynthesis.MultiplexedPhases
open scoped Matrix.Norms.L2Operator
variable {K m : ℕ} {S : Finset (Fin K)}

theorem dephased_increment (e : Fin m ≃ S) (hm : 2 ≤ m) (hK : 2 ≤ K)
    (W : unitaryGroup (Config K) ℂ) (V : Register K) (hv : IsSelfAdjoint V)
    (l : Config m → ℝ) (r : OutsideConfiguration (fun _ : Fin K => Bool) S → ℝ)
    (a : Fin 3 × Fin 3 → Config m → ℝ)
    (b : Fin 3 × Fin 3 → OutsideConfiguration (fun _ : Fin K => Bool) S → ℝ)
    (ha : ∀ i x, |a i x| ≤ 1) (hb : ∀ i y, |b i y| ≤ 1) (u : Fin 3 × Fin 3 → ℝ)
    {δ g : ℝ} (hδ : ∀ i, |u i| ≤ δ) (hg : 0 < g)
    (hdiag : ∀ x, (star W.val*V*W.val) x x =
      ((∑ i, u i*a i (blockSplit e x).1*b i (blockSplit e x).2 : ℝ):ℂ))
    (hs : ∀ x y : Config K, x ≠ y → g ≤
      |(l (blockSplit e x).1+r (blockSplit e x).2)-(l (blockSplit e y).1+r (blockSplit e y).2)|)
    (t : ℝ) (q : ℕ) :
    let D := diagonal fun x => ((l (blockSplit e x).1+r (blockSplit e x).2:ℝ):ℂ)
    HasProjectiveCircuitApproximation K
      (2*‖W.val-1‖ + 4*(1+|t| *‖V‖)*(Real.sqrt packConstant/g)*‖V‖ +
        9*(4/2^q*(|t| *δ)))
      (3*2^S.card + 3*2^Sᶜ.card + 9*(3*2^Sᶜ.card+q*readoutCost m Sᶜ.card))
      (unitaryEvolution (W.val*D*star W.val+V) t) := by
  intro D
  letI : CStarAlgebra (Register K) := {}
  let B := star W.val*V*W.val
  let d (x : Config K) := l (blockSplit e x).1+r (blockSplit e x).2
  let z (x : Config K) := ∑ i, u i*a i (blockSplit e x).1*b i (blockSplit e x).2
  have hB : IsSelfAdjoint B := by
    change star (star W.val*V*W.val) = star W.val*V*W.val
    simp only [star_mul,star_star,hv.star_eq,mul_assoc]
  have hbn : ‖B‖=‖V‖ := by
    dsimp only [B]
    rw [CStarRing.norm_mul_mem_unitary _ W.property,CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem W.property)]
  have hD : IsSelfAdjoint D := by
    change (diagonal _)ᴴ = diagonal _
    rw [Matrix.diagonal_conjTranspose]
    congr 1; funext i; exact Complex.conj_ofReal _
  have hform : W.val*D*star W.val + V = W.val*(D+B)*star W.val := by
    have hw := (Unitary.mem_iff.mp W.property).2
    rw [mul_add,add_mul]
    congr 1
    dsimp only [B]
    simp only [mul_assoc,←mul_assoc W.val (star W.val),hw,one_mul,mul_one]
  let U := unitaryEvolution (D+B) t
  have hU : U∈unitary (Register K) := unitaryEvolution_mem_unitary (hD.add hB) t
  have hnu : ‖U‖=1 := CStarRing.norm_of_mem_unitary hU
  have hrot := unitary_conjugation_norm_sub_le W.val (1 : Register K) U W.property (one_mem _)
  simp only [one_mul,star_one,hnu,mul_one] at hrot
  have hmod := separated_dephasing d B hB hg hs t
  rw [hbn] at hmod
  have hsum : D+diagonal (fun x => B x x)=diagonal (fun x => ((d x+z x:ℝ):ℂ)) := by
    dsimp only [D]
    rw [Matrix.diagonal_add]
    exact congrArg diagonal (funext fun x => by
      change (d x:ℂ)+B x x=_
      exact (congrArg (fun v : ℂ => (d x:ℂ)+v) (show B x x=(z x:ℂ) from hdiag x)).trans
        (Complex.ofReal_add (d x) (z x)).symm)
  change ‖U-unitaryEvolution (D+diagonal (fun x => B x x)) t‖ ≤ _ at hmod
  rw [hsum,unitaryEvolution_diagonal] at hmod
  let F (x : Config K) := t*l (blockSplit e x).1+t*r (blockSplit e x).2 +
    ∑ i, a i (blockSplit e x).1*((t*u i)*b i (blockSplit e x).2)
  have he (x : Config K) : t*(d x+z x)=F x := by
    dsimp only [F,d,z]
    rw [mul_add,mul_add,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hmat : diagonal (fun x => Complex.exp (-(Complex.I*((t:ℂ)*((d x+z x:ℝ):ℂ))))) =
      phases F := by
    unfold phases
    apply congrArg diagonal
    funext x
    rw [← Complex.ofReal_mul,he]
    simp only [neg_mul]
  rw [hmat] at hmod
  have hcoef (i) : |t*u i| ≤ |t| *δ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hδ i) (abs_nonneg _)
  obtain ⟨c,hc,C,hC,hfit⟩ := bond_energy_circuit e hm hK (fun x => t*l x) (fun y => t*r y)
    a b ha hb (fun i => t*u i) q hcoef
  refine ⟨c,hc,C,hC,?_⟩
  have hunit : IsUnit W.val := ⟨⟨W.val,star W.val,(Unitary.mem_iff.mp W.2).2,
    (Unitary.mem_iff.mp W.2).1⟩,rfl⟩
  have hu : unitaryEvolution (W.val*(D+B)*star W.val) t = W.val*U*star W.val := by
    rw [← inv_eq_star_of_mem_unitary W.property,unitaryEvolution_conj _ _ hunit]
  rw [hform,hu]
  calc
    _ ≤ ‖W.val*U*star W.val-U‖ + ‖U-phases F‖ + ‖phases F-c • C.eval.val‖ := by
      exact (norm_sub_le_norm_sub_add_norm_sub _ U _).trans
        ((add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub U (phases F) _)).trans_eq (add_assoc ..).symm)
    _ ≤ _ := add_le_add (add_le_add hrot hmod) hfit

#print axioms dephased_increment
end
end GaloisForLFunctions.HTGeometry.WeakBonds.SeparableShifts
