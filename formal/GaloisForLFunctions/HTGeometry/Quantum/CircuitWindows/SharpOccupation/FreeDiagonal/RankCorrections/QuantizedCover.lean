import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.RankCorrections.ReadingArcs
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.FiniteCover

/-! # Haar cost of discarding singular directions in a diagonal layer -/

open Matrix Set Finset MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal.RankCorrections
noncomputable section
variable {I J B L : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [Fintype B]
  [Nonempty B] [Fintype L]
private abbrev Mat (I : Type*) := Matrix I I ℂ
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

def quantizedTarget (W V : Mat I) (p : L→ℂ) (r : ℕ) (ε : ℝ) : Set (UnitAddTorus I) :=
  {z | ∃ (w : I→L) (R : Mat I), R.rank≤r ∧ ‖R‖≤4 ∧
    ‖UnitaryBalls.packet z-W*diagonal (fun i => p (w i))*star V-R‖≤ε}

/-- Half the exceptional-coordinate allowance covers the compressed columns
and half covers the arbitrary rank correction. Neither incurs a new label. -/
theorem quantized_bound (e : J×B≃I) (W V : Mat I) (hW : W∈unitary _) (hV : V∈unitary _)
    (p : L→ℂ) (hp : ∀ l, ‖p l‖=1) (r : ℕ) {κ ε γ δ x τ : ℝ} (hb : ∀ i j, ‖W i j‖^2≤κ)
    (hγ : 0<γ) (hδ : 0<δ) (hr : (ε+γ)^2+4*δ<2) (hx : x∈Ico (0:ℝ) 1)
    (htol : 0≤zeroGateArcTolerance x) (harc : (ε+γ)^2+4*δ≤(zeroGateArcTolerance x)^2)
    (hτ : 0<τ) (hτ₁ : τ≤1)
    (hmesh : 2*((Fintype.card B:ℝ)*(κ*Fintype.card I))≤(Fintype.card J:ℝ)*δ^2)
    (hrank : 32*(r:ℝ)≤(Fintype.card J:ℝ)*γ^2) :
    volume.real (quantizedTarget W V p r ε)≤
      (((Fintype.card B:ℝ)*Fintype.card L)/τ)^Fintype.card J*(x+τ)^Fintype.card I := by
  classical
  let y (f : J→B×L) (i : I) := Complex.exp (((sampledReading e W V p f i).arg:ℂ)*Complex.I)
  let A (f : J→B×L) := fewMisses (fun i => chordTest (y f i) x) (Fintype.card J)
  have hsub : quantizedTarget W V p r ε ⊆ ⋃ f, A f := by
    rintro z ⟨w,R,hR,hN,hfit⟩
    obtain ⟨f,S,T,hS,hT,hgood⟩ := corrected_readings e W V hW hV p hp w hb
      (fun i => ((z i).toCircle:ℂ)) (fun _ => Circle.norm_coe _) R hδ hγ hr hfit
    refine mem_iUnion.mpr ⟨f,S∪T,?_,fun i hi => (sq_le_sq₀ (norm_nonneg _) htol).mp ((hgood i hi).trans harc)⟩
    have hs : 2*(S.card:ℝ)≤Fintype.card J := (mul_le_mul_iff_left₀ (sq_pos_of_pos hδ)).mp (by
      linarith only [hS,hmesh])
    have hmass : (R.rank:ℝ)*‖R‖^2≤(r:ℝ)*16 := mul_le_mul (Nat.cast_le.mpr hR)
      ((pow_le_pow_left₀ (norm_nonneg _) hN 2).trans_eq (by norm_num)) (sq_nonneg _) (Nat.cast_nonneg _)
    have ht : 2*(T.card:ℝ)≤Fintype.card J := (mul_le_mul_iff_left₀ (sq_pos_of_pos hγ)).mp (by
      linarith only [hT,hmass,hrank])
    apply (Finset.card_union_le S T).trans
    exact_mod_cast (show (S.card:ℝ)+T.card≤Fintype.card J by linarith only [hs,ht])
  have hmass (f : J→B×L) : volume.real (A f)≤(x+τ)^Fintype.card I/τ^Fintype.card J := by
    apply (le_div_iff₀ (pow_pos hτ _)).mpr
    rw [mul_comm]
    exact exceptional_chord_mass _ (fun _ => Complex.norm_exp_ofReal_mul_I _) hx hτ hτ₁ _
  calc
    _ ≤ ∑ f, volume.real (A f) := (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le A)
    _ ≤ ∑ _f : J→B×L, (x+τ)^Fintype.card I/τ^Fintype.card J := sum_le_sum fun f _ => hmass f
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_prod,nsmul_eq_mul,Nat.cast_pow,Nat.cast_mul,div_pow]
      ring

#print axioms quantized_bound
end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal.RankCorrections
