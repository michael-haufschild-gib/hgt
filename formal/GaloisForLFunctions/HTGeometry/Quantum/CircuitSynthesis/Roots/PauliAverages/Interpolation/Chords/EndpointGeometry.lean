import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Chords.Operator
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Chords.PrincipalAngles
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.BorrowedWire.Interpolation.ChordControl

/-! # Unitary interpolation between two fitted endpoint matrices -/

open Matrix Complex
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Interpolation.Chords
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

private def travel (A V : unitary (Mat I)) (φ : I → ℝ) (u : ℝ) : unitary (Mat I) :=
  A*⟨packet V (fun i => u*φ i),packet_unitary ..⟩

private theorem in_frame (G : unitary (Mat I)) (X : Mat I) :
    ‖star G.val*X-1‖=‖X-G.val‖ := by
  rw [←(Unitary.mem_iff.mp G.2).1,←mul_sub,CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem G.2)]

private theorem chord_dist (A B C D : Mat I) {u : ℝ} (hu : 0≤u) (hu' : u≤1)
    (h₀ : ‖A-C‖≤1/10) (h₁ : ‖B-D‖≤1/10) :
    ‖affine A B u-affine C D u‖≤1/10 := by
  have he : affine A B u-affine C D u=((1-u:ℝ):ℂ) • (A-C)+(u:ℂ) • (B-D) := by
    simp only [affine,smul_sub]; abel
  rw [he]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hu,
    Real.norm_of_nonneg (sub_nonneg.mpr hu')]
  linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hu'),
    mul_le_mul_of_nonneg_left h₁ hu]

/-- The true arc may rotate by 0.201 radians about its middle energy.
The principal geodesic between two independently fitted endpoints then
stays within the physical crossing margin at every intermediate date. -/
theorem fitted_arc (A B S V : unitary (Mat I)) (φ : I → ℝ) (hφ : ∀ i, |φ i|≤201/1000)
    (h₀ : ‖S.val-A.val‖≤1/10) (h₁ : ‖S.val*packet V φ-B.val‖≤1/10) :
    ∃ T : unitary (Mat I), ∃ θ : I → ℝ, (A⁻¹*B).val=packet T θ ∧ (∀ i, |θ i|≤21/50) ∧
      ∀ u∈Set.Icc (0:ℝ) 1,
        ‖S.val*packet V (fun i => u*φ i)-A.val*packet T (fun i => u*θ i)‖+1/400<9/80 := by
  have hzero : packet V (fun _ => 0)=1 := by simp [packet,phaseValue,inBasis,(Unitary.mem_iff.mp V.2).2]
  have hstep := packet_distance V φ (fun _ => 0) (by norm_num : (0:ℝ)≤201/1000)
    (fun i => by simpa only [sub_zero] using hφ i)
  rw [hzero] at hstep
  have hm : ‖S.val*packet V φ-S.val‖≤201/1000 := by
    calc
      _ = ‖S.val*(packet V φ-1)‖ := by rw [mul_sub,mul_one]
      _ ≤ _ := by rwa [CStarRing.norm_mem_unitary_mul _ S.2]
  have hd : ‖(A⁻¹*B).val-1‖≤401/1000 := by
    change ‖star A.val*B.val-1‖≤_
    rw [in_frame]
    have h := norm_sub_le_norm_sub_add_norm_sub B.val (S.val*packet V φ) A.val
    have h' := norm_sub_le_norm_sub_add_norm_sub (S.val*packet V φ) S.val A.val
    rw [norm_sub_rev B.val (S.val*packet V φ)] at h
    linarith only [h,h',h₀,h₁,hm]
  obtain ⟨T,θ,hT,hθ⟩ := principal_packet (A⁻¹*B) hd
  have hB : B.val=A.val*packet T θ := by
    rw [←hT]
    exact congrArg Subtype.val (mul_inv_cancel_left A B).symm
  refine ⟨T,θ,hT,hθ,?_⟩
  rintro u ⟨hu,hu'⟩
  let Y := travel S V φ u
  let G := travel A T θ u
  let chordY := affine S.val (S.val*packet V φ) u
  let chordG := affine A.val B.val u
  have hy := (operator_chord S V φ hu hu' (by norm_num) hφ).1
  change ‖star Y.val*chordY-1‖≤_ at hy
  rw [in_frame,norm_sub_rev] at hy
  have hbetween : ‖chordY-chordG‖≤1/10 := chord_dist _ _ _ _ hu hu' h₀ h₁
  have hdist : ‖Y.val-chordG‖≤53/500 := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub Y.val chordY chordG,hy,hbetween]
  have hx := operator_chord A T θ hu hu' (by norm_num) hθ
  rw [←hB] at hx
  let X := star G.val*chordG
  change ‖X-1‖≤_ ∧ ‖star X-X‖≤_ at hx
  have hd' : ‖(G⁻¹*Y).val-X‖≤53/500 := by
    change ‖star G.val*Y.val-star G.val*chordG‖≤_
    rwa [←mul_sub,CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem G.2)]
  have hh := BorrowedWire.Interpolation.physical_chord_margin (G⁻¹*Y) X hd'
    (hx.1.trans (by norm_num)) (hx.2.trans (by norm_num))
  change ‖star G.val*Y.val-1‖+1/400<9/80 at hh
  rwa [in_frame] at hh

#print axioms fitted_arc
end
end GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Interpolation.Chords
