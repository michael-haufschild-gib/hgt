import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.FiniteCover
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.PhaseMesh
import GaloisForLFunctions.HTGeometry.StaticLocalLaboratoryComplexityGrowthLaw

/-! # Enclosing a free diagonal layer with finite nets of frames -/

open Matrix Set MeasureTheory Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
noncomputable section
variable {I J B : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [Fintype B] [Nonempty B]
private abbrev Mat (I : Type*) := Matrix I I ℂ
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- Absolute phases fitted by an arbitrary diagonal layer with one
delocalized frame, after allowing operator mesh η on both frames. -/
def meshFits (F G : Finset (unitary (Mat I))) (a η ε : ℝ) : Set (UnitAddTorus I) :=
  {z | ∃ (W V : unitary (Mat I)) (w : I → ℂ), (∀ i, ‖w i‖=1) ∧
    (∀ i j, ‖W.val i j‖≤a) ∧ (∃ U∈F, ‖W.val-U.val‖≤η) ∧ (∃ U∈G, ‖V.val-U.val‖≤η) ∧
    ‖UnitaryBalls.packet z-W.val*diagonal w*star V.val‖≤ε}

/-- Each frame net is paid once; the freely chosen diagonal phases pay
only one label per block. -/
theorem mesh_mass (e : J × B ≃ I) (F G : Finset (unitary (Mat I))) (m : ℕ) (hm : 0 < m)
    {a η ε δ x τ : ℝ} (hδ : 0<δ) (hx : x∈Ico (0:ℝ) 1) (htol : 0≤zeroGateArcTolerance x)
    (hτ : 0<τ) (hτ₁ : τ≤1) :
    let E := ε+η+2*Real.pi/m+η
    E^2+4*δ<2 → E^2+4*δ≤(zeroGateArcTolerance x)^2 →
    (Fintype.card B:ℝ)*((a+η)^2*Fintype.card I)≤(Fintype.card J:ℝ)*δ^2 →
    volume.real (meshFits F G a η ε) ≤ (F.card:ℝ)*G.card*
      (((Fintype.card B:ℝ)*m)/τ)^Fintype.card J*(x+τ)^Fintype.card I := by
  classical
  intro E hr harc hsmall
  obtain ⟨p,hp,hgrid⟩ := diagonal_mesh (I:=I) m hm
  let A (k : ↥F × ↥G) : Set (UnitAddTorus I) :=
    if ∀ i j, ‖k.1.val.val i j‖≤a+η then quantizedFits k.1.val.val k.2.val.val p E else ∅
  have hsub : meshFits F G a η ε ⊆ ⋃ k, A k := by
    rintro z ⟨W,V,w,hw,ha,⟨W',hF,hW⟩,⟨V',hG,hV⟩,hh⟩
    let k : ↥F × ↥G := (⟨W',hF⟩,⟨V',hG⟩)
    refine mem_iUnion.mpr ⟨k,?_⟩
    have hb := mesh_entry W.val W'.val ha hW
    rw [show A k=quantizedFits W'.val V'.val p E from if_pos hb]
    obtain ⟨f,hf⟩ := hgrid w hw
    let D : unitary (Mat I) := ⟨diagonal w,StaticLocalLaboratoryComplexityGrowthLaw.mem_unitaryGroup_diagonal_general _ hw⟩
    let D' : unitary (Mat I) := ⟨diagonal (fun i => p (f i)),StaticLocalLaboratoryComplexityGrowthLaw.mem_unitaryGroup_diagonal_general _ (fun i => hp (f i))⟩
    have hf' : ‖D.val-D'.val‖≤2*Real.pi/m := hf
    have h := frame_error W V W' V' D D'
    refine ⟨f,(norm_sub_le_norm_sub_add_norm_sub _ (W.val*D.val*star V.val) _).trans ?_⟩
    dsimp only [E]
    change ‖UnitaryBalls.packet z-W.val*D.val*star V.val‖≤ε at hh
    linarith only [hh,h,hW,hV,hf']
  let M := (((Fintype.card B:ℝ)*m)/τ)^Fintype.card J*(x+τ)^Fintype.card I
  have hpos : 0≤x+τ := add_nonneg hx.1 hτ.le
  have hm' : 0≤M := by dsimp only [M]; positivity
  have hb (k : ↥F × ↥G) : volume.real (A k)≤M := by
    dsimp only [A]
    split_ifs with h
    · have hh i j := pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
      simpa only [Fintype.card_fin,M] using quantized_mass e k.1.val.val k.2.val.val
        k.1.val.2 k.2.val.2 p hp hh hδ hr hx htol harc hτ hτ₁ hsmall
    · simpa only [measureReal_empty] using hm'
  calc
    _ ≤ ∑ k, volume.real (A k) := (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le A)
    _ ≤ ∑ _k : ↥F × ↥G, M := sum_le_sum fun k _ => hb k
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul,M]; ring

#print axioms mesh_mass
end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
