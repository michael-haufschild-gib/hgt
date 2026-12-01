import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.AlmostAllArcs
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.ArcProbability

/-! # Haar occupation of one phase layer between two fixed frames -/

open Matrix MeasureTheory Set Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
noncomputable section
variable {I J B L : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [Fintype B]
  [Nonempty B] [Fintype L]
private abbrev Mat (I : Type*) := Matrix I I ℂ
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- Independent absolute phases captured by a quantized free diagonal layer. -/
def quantizedFits (W V : Mat I) (p : L → ℂ) (ε : ℝ) : Set (UnitAddTorus I) :=
  {z | ∃ w : I → L, ‖UnitaryBalls.packet z-W*diagonal (fun i => p (w i))*star V‖≤ε}

/-- With q columns per block, the cover pays one position, one phase
label and one exceptional-coordinate penalty per block. -/
theorem quantized_mass (e : J × B ≃ I) (W V : Mat I) (hW : W∈unitary _) (hV : V∈unitary _)
    (p : L → ℂ) (hp : ∀ l, ‖p l‖=1) {κ ε δ x τ : ℝ} (hbound : ∀ i j, ‖W i j‖^2≤κ)
    (hδ : 0<δ) (hr : ε^2+4*δ<2) (hx : x∈Ico (0:ℝ) 1) (htol : 0≤zeroGateArcTolerance x)
    (harc : ε^2+4*δ≤(zeroGateArcTolerance x)^2) (hτ : 0<τ) (hτ₁ : τ≤1)
    (hsmall : (Fintype.card B:ℝ)*(κ*Fintype.card I)≤(Fintype.card J:ℝ)*δ^2) :
    volume.real (quantizedFits W V p ε) ≤
      (((Fintype.card B:ℝ)*Fintype.card L)/τ)^Fintype.card J*(x+τ)^Fintype.card I := by
  classical
  let y (f : J → B × L) (i : I) := Complex.exp (((sampledReading e W V p f i).arg:ℂ)*Complex.I)
  let A (f : J → B × L) := fewMisses (fun i => chordTest (y f i) x) (Fintype.card J)
  have hsub : quantizedFits W V p ε ⊆ ⋃ f, A f := by
    rintro z ⟨w,hw⟩
    obtain ⟨f,S,hS,hg⟩ := almost_all_readings e W V hW hV p hp w hbound
      (fun i => ((z i).toCircle:ℂ)) (fun i => Circle.norm_coe _) hδ.le hr hw
    refine mem_iUnion.mpr ⟨f,S,?_,?_⟩
    · exact_mod_cast ((mul_le_mul_iff_left₀ (sq_pos_of_pos hδ)).mp (hS.trans hsmall))
    · intro i hi
      exact (sq_le_sq₀ (norm_nonneg _) htol).mp ((hg i hi).trans harc)
  have hmass (f : J → B × L) : volume.real (A f)≤(x+τ)^Fintype.card I/τ^Fintype.card J := by
    apply (le_div_iff₀ (pow_pos hτ _)).mpr
    rw [mul_comm]
    exact exceptional_chord_mass _ (fun _ => Complex.norm_exp_ofReal_mul_I _) hx hτ hτ₁ _
  calc
    _ ≤ ∑ f, volume.real (A f) := (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le A)
    _ ≤ ∑ _f : J → B × L, (x+τ)^Fintype.card I/τ^Fintype.card J := sum_le_sum fun f _ => hmass f
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_prod,nsmul_eq_mul,Nat.cast_pow,Nat.cast_mul,div_pow]
      ring

#print axioms quantized_mass
end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
