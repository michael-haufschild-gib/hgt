import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.RankCorrections.QuantizedCover
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.FrameCover

/-! # Finite frame nets with an adaptive low-rank error -/

open Matrix Set MeasureTheory Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal.RankCorrections
noncomputable section
variable {I J B : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [Fintype B] [Nonempty B]
private abbrev Mat (I : Type*) := Matrix I I ℂ
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- Both outside frames have prescribed finite nets. The correction may depend on the phase point. -/
def meshTarget (F G : Finset (unitary (Mat I))) (r : ℕ) (a η ε : ℝ) : Set (UnitAddTorus I) :=
  {z | ∃ (W V : unitary (Mat I)) (w : I→ℂ), (∀ i, ‖w i‖=1) ∧
    (∀ i j, ‖W.val i j‖≤a) ∧ (∃ U∈F, ‖W.val-U.val‖≤η) ∧ (∃ U∈G, ‖V.val-U.val‖≤η) ∧
    ∃ R : Mat I, R.rank≤r ∧ ‖R‖≤4 ∧ ‖UnitaryBalls.packet z-W.val*diagonal w*star V.val-R‖≤ε}

theorem mesh_bound (e : J×B≃I) (F G : Finset (unitary (Mat I))) (r m : ℕ) (hm : 0 < m)
    {a η ε γ δ x τ : ℝ} (hγ : 0<γ) (hδ : 0<δ) (hx : x∈Ico (0:ℝ) 1)
    (htol : 0≤zeroGateArcTolerance x) (hτ : 0<τ) (hτ₁ : τ≤1) :
    let E := ε+η+2*Real.pi/m+η
    (E+γ)^2+4*δ<2 → (E+γ)^2+4*δ≤(zeroGateArcTolerance x)^2 →
    2*((Fintype.card B:ℝ)*((a+η)^2*Fintype.card I))≤(Fintype.card J:ℝ)*δ^2 →
    32*(r:ℝ)≤(Fintype.card J:ℝ)*γ^2 →
    volume.real (meshTarget F G r a η ε) ≤ (F.card:ℝ)*G.card*
      (((Fintype.card B:ℝ)*m)/τ)^Fintype.card J*(x+τ)^Fintype.card I := by
  classical
  intro E hr htol' hsmall hR
  obtain ⟨p,hp,hgrid⟩ := diagonal_mesh (I:=I) m hm
  let A (k : ↥F×↥G) : Set (UnitAddTorus I) :=
    if ∀ i j, ‖k.1.val.val i j‖≤a+η then quantizedTarget k.1.val.val k.2.val.val p r E else ∅
  have hsub : meshTarget F G r a η ε ⊆ ⋃ k, A k := by
    rintro z ⟨W,V,w,hw,ha,⟨W',hF,hW⟩,⟨V',hG,hV⟩,R,hRank,hN,hfit⟩
    let k : ↥F×↥G := (⟨W',hF⟩,⟨V',hG⟩)
    refine mem_iUnion.mpr ⟨k,?_⟩
    rw [show A k=quantizedTarget W'.val V'.val p r E from if_pos (mesh_entry W.val W'.val ha hW)]
    obtain ⟨f,hf⟩ := hgrid w hw
    let D : unitary (Mat I) := ⟨diagonal w,StaticLocalLaboratoryComplexityGrowthLaw.mem_unitaryGroup_diagonal_general _ hw⟩
    let D' : unitary (Mat I) := ⟨diagonal (fun i => p (f i)),
      StaticLocalLaboratoryComplexityGrowthLaw.mem_unitaryGroup_diagonal_general _ (fun i => hp (f i))⟩
    have hd : ‖D.val-D'.val‖≤2*Real.pi/m := hf
    let U := W.val*D.val*star V.val
    let U' := W'.val*D'.val*star V'.val
    have he : UnitaryBalls.packet z-U'-R=(UnitaryBalls.packet z-U-R)+(U-U') := by abel
    refine ⟨f,R,hRank,hN,?_⟩
    change ‖UnitaryBalls.packet z-U'-R‖≤E
    rw [he]
    apply (norm_add_le ..).trans
    have hcomp : ‖U-U'‖≤‖W.val-W'.val‖+‖D.val-D'.val‖+‖V.val-V'.val‖ := frame_error W V W' V' D D'
    change ‖UnitaryBalls.packet z-U-R‖≤ε at hfit
    dsimp only [E]
    linarith only [hfit,hcomp,hW,hV,hd]
  let M := (((Fintype.card B:ℝ)*m)/τ)^Fintype.card J*(x+τ)^Fintype.card I
  have hpos : 0≤x+τ := add_nonneg hx.1 hτ.le
  have hm' : 0≤M := by dsimp only [M]; positivity
  have hb (k : ↥F×↥G) : volume.real (A k)≤M := by
    dsimp only [A]
    split_ifs with h
    · have hh i j := pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
      simpa only [Fintype.card_fin,M] using quantized_bound e k.1.val.val k.2.val.val
        k.1.val.2 k.2.val.2 p hp r hh hγ hδ hr hx htol htol' hτ hτ₁ hsmall hR
    · simpa only [measureReal_empty] using hm'
  calc
    _ ≤ ∑ k, volume.real (A k) := (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le A)
    _ ≤ ∑ _k : ↥F×↥G, M := sum_le_sum fun k _ => hb k
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul,M]; ring

end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal.RankCorrections
