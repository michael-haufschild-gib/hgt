import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.ProjectionProducts
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.OrderedReadings
import GaloisForLFunctions.HTGeometry.RepresentationFracture

/-! # A fixed-error test of ordered causal absences -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (I : Type*) := Matrix I I ℂ
private abbrev Test (I : Type*) [Fintype I] [DecidableEq I] := unitary (Mat I) × unitary (Mat I)

private theorem half_projection (a : Test I) (h : IsSelfAdjoint (a.1.val*a.2.val)) :
    IsStarProjection (singleReading (1/2) a) := by
  let R := a.1.val*a.2.val
  have hR : R*R=1 := by
    have hu := (Unitary.mem_iff.mp (mul_mem a.1.2 a.2.2)).1
    rwa [h.star_eq] at hu
  have he : singleReading (1/2) a=involutionProjection (-R) := by
    dsimp only [singleReading,involutionProjection,R]
    norm_num only [sub_neg_eq_add,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_ofNat,smul_add]
  constructor
  · rw [he]
    exact involutionProjection_isIdempotent _ (by simpa only [neg_mul,mul_neg,neg_neg] using hR)
  · change star (singleReading (1/2) a)=_
    simp only [singleReading,star_add,star_smul,star_one,Complex.star_def,Complex.conj_ofReal,h.star_eq]

private theorem half_quarter (a : Test I) :
    let Φ := Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ)
    relax (Φ (singleReading (1/2) a)) (1/2)=Φ (singleReading (1/4) a) := by
  intro Φ
  simp only [relax,singleReading,map_add,map_smul,map_one,smul_sub,smul_add,smul_smul]
  push_cast
  module

/-- The change between inclusion probabilities one half and one quarter
is uniformly bounded whenever the ordered missing transfers make every
individual paired reading self-adjoint. -/
theorem ordered_variation (V : unitary (Mat I)) (L : List (Test I)) :
    let T := L.map (conjugated V)
    T.Pairwise (fun a b => Commute a.2.val b.1.val ∧ Commute a.2.val b.2.val) →
    (∀ a∈T, IsSelfAdjoint (a.1.val*a.2.val)) →
    ‖star V.val*sandwichMean (1/2) L V.val-star V.val*sandwichMean (1/4) L V.val‖≤1/Real.sqrt 3 := by
  intro T horder hself
  let Φ := Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ)
  let P (a : Test I) := Φ (singleReading (1/2) a)
  have hproj (X) (hX : X∈T.map P) : IsStarProjection X := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hX
    exact (half_projection a (hself a ha)).map Φ
  have h := projection_product_half (T.map P) hproj
  have hh : (T.map P).prod=Φ ((T.map (singleReading (1/2))).prod) := by
    simp only [T,P,map_list_prod,List.map_map,Function.comp_def]
  have hq : ((T.map P).map (fun X => relax X (1/2))).prod=Φ ((T.map (singleReading (1/4))).prod) := by
    simp only [T,P,Φ,map_list_prod,List.map_map,Function.comp_def,half_quarter]
  rw [hh,hq,←map_sub,Matrix.l2_opNorm_toEuclideanCLM] at h
  rw [ordered_reading V (1/2) L horder,ordered_reading V (1/4) L horder]
  exact h

/-- A physical reading gap above 1/√3 costs at most four times the
projective fitting error beyond the causal threshold. -/
theorem fit_variation (U V : unitary (Mat I)) (L : List (Test I))
    (horder : (L.map (conjugated V)).Pairwise fun a b => Commute a.2.val b.1.val ∧ Commute a.2.val b.2.val)
    (hself : ∀ a∈L.map (conjugated V), IsSelfAdjoint (a.1.val*a.2.val)) :
    ‖star U.val*sandwichMean (1/2) L U.val-star U.val*sandwichMean (1/4) L U.val‖≤
      1/Real.sqrt 3+4*‖U.val-V.val‖ := by
  let m (W : unitary (Mat I)) (p : ℝ) := star W.val*sandwichMean p L W.val
  have hc := ordered_variation V L horder hself
  have hh := reading_stability (1/2) (by norm_num) L U V
  have hq := reading_stability (1/4) (by norm_num) L U V
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (m U (1/2)) (m V (1/2)) (m U (1/4))
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (m V (1/2)) (m V (1/4)) (m U (1/4))
  rw [norm_sub_rev (m V (1/4))] at h₂
  dsimp only [m] at h₁ h₂
  linarith only [h₁,h₂,hc,hh,hq]

#print axioms fit_variation
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
