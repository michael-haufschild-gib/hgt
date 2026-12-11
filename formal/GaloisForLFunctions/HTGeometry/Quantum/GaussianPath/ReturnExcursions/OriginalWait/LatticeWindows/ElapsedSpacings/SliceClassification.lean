import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.ElapsedSpacings.AffineLattice
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.BoxCapacity

/-! # Three possible homogeneous coordinates in the marked cube -/
open Matrix Set
namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.ElapsedSpacings
open KleinbockMargulis
open private extend apply_extend from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.ElapsedSpacings.AffineLattice
noncomputable section

private theorem base_eq {m : ℕ} (a : ℝ) (w y : Fin m→ℝ) :
    extend a (fun i => w i*y i) (Matrix.diagonal w)=windingLattice a w y := by
  ext i j
  simp only [extend,windingLattice,Matrix.diagonal_mul,Matrix.transpose_apply]
  induction i using Fin.cases with
  | zero => induction j using Fin.cases <;> simp [unipotentMat]
  | succ i =>
    induction j using Fin.cases with
    | zero => simp [unipotentMat]
    | succ j => by_cases h : i=j <;> simp [unipotentMat,h,eq_comm,Matrix.diagonal_apply]

private theorem block_image {k : ℕ} (b : ℝ) (c : Fin k→ℝ) (M : Matrix (Fin k) (Fin k) ℝ)
    (p : ℤ) (u : Fin k→ℤ) :
    (extend b c M).mulVec (intToReal (Fin.cons p u))=
      Fin.cons (b*(p:ℝ)) (fun i => c i*p+M.mulVec (intToReal u) i) := by
  have h : intToReal (Fin.cons p u)=Fin.cons (p:ℝ) (intToReal u) := by
    funext i; induction i using Fin.cases <;> rfl
  rw [h,apply_extend]

private theorem slice_zero {k : ℕ} {R : ℝ} (hR : 0<R) (c : Fin k→ℝ) (M : Matrix (Fin k) (Fin k) ℝ)
    (u : Fin k→ℤ) :
    ‖(extend (R/2) c M).mulVec (intToReal (Fin.cons 0 u))‖<R ↔ ‖M.mulVec (intToReal u)‖<R := by
  rw [block_image,pi_norm_lt_iff hR,pi_norm_lt_iff hR]
  simp only [Int.cast_zero,mul_zero,zero_add]
  constructor
  · intro h i; exact h i.succ
  · intro h i; induction i using Fin.cases with
    | zero => simpa only [Fin.cons_zero,norm_zero] using hR
    | succ j => exact h j

/-- The marked cube meets just the zero slice and the two oriented affine
slices. Reversal identifies the latter. The only other cause of a short
vector is a short vector of the original homogeneous winding lattice. -/
theorem affine_cusp_iff {m : ℕ} {R : ℝ} (hR : 0<R) (a : ℝ) (w γ y : Fin m→ℝ) :
    let A := affineLattice (R/2) a w γ y
    latticeDelta A<R ↔ latticeDelta (windingLattice a w y)<R ∨
      ∃ z : Fin (m+2)→ℤ, z 0=1 ∧ ‖A.mulVec (intToReal z)‖<R := by
  intro A
  let c := Fin.cons (α:=fun _=>ℝ) 0 fun i => w i*γ i
  let M := windingLattice a w y
  have hA : A=extend (R/2) c M := by
    dsimp only [A,affineLattice,M,c]
    rw [base_eq]
  constructor
  · intro hh
    obtain ⟨z,hne,hz⟩ := exists_of_latticeDelta_lt (by omega) hh
    change ‖A.mulVec (intToReal z)‖<R at hz
    let u := Fin.tail z
    have he : Fin.cons (z 0) u=z := Fin.cons_self_tail z
    have hfirst := (pi_norm_lt_iff hR).mp hz 0
    rw [hA,←he,block_image,Fin.cons_zero,Real.norm_eq_abs,abs_mul,abs_of_pos (half_pos hR)] at hfirst
    have hp : |(z 0:ℝ)|<2 := by
      apply (mul_lt_mul_iff_right₀ (half_pos hR)).mp
      linarith only [hfirst]
    have hint : |z 0|<(2:ℤ) := by exact_mod_cast hp
    rcases abs_lt.mp hint with ⟨hl,hu⟩
    rcases (show z 0=0 ∨ z 0=1 ∨ z 0= -1 by omega) with h|h|h
    · left
      have hu' : u≠0 := by
        intro hz'
        apply hne
        rw [←he,h,hz']; funext i; induction i using Fin.cases <;> rfl
      apply (latticeDelta_le M hu').trans_lt
      apply (slice_zero hR c M u).mp
      rw [←hA,←h,he]
      exact hz
    · exact Or.inr ⟨z,h,hz⟩
    · right
      have hneg : intToReal (-z)= -intToReal z := by funext i; simp [intToReal]
      exact ⟨-z,by simp [h],by simpa only [hneg,Matrix.mulVec_neg,norm_neg] using hz⟩
  · rintro (h|⟨z,hz,hn⟩)
    · obtain ⟨u,hne,hu⟩ := exists_of_latticeDelta_lt (by omega) h
      have hne' : Fin.cons (0:ℤ) u ≠ 0 := fun he => hne (by funext i; exact congrFun he i.succ)
      apply (latticeDelta_le A hne').trans_lt
      rw [hA]
      exact (slice_zero hR c M u).mpr hu
    · exact (latticeDelta_le A (fun hh => one_ne_zero (hz.symm.trans (congrFun hh 0)))).trans_lt hn

#print axioms affine_cusp_iff
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.ElapsedSpacings
