import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.SubgroupRanks.HighRank
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

/-! # Exact rank threshold over all simultaneous winding shears -/
open Matrix Finset Set Module
namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.SubgroupRanks
open KleinbockMargulis
open private axis_product from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.SubgroupRanks.HighRank
open private shear_apply from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.SubgroupRanks.ShearMinors
noncomputable section

/-- A full independent tuple of integer points spans a sublattice of
integral index, so its wedge bounds the primitive subgroup wedge above. -/
private theorem span_wedge_le {j n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Fin j→Fin n→ℤ) (hi : LinearIndependent ℚ (fun b=>intToRat (X b))) :
    let W := Submodule.span ℚ (range (fun b=>intToRat (X b)))
    latticeRank W=j ∧ latticeWedgeNorm A W≤wedgeNorm (fun b=>A.mulVec (intToReal (X b))) := by
  intro W
  have hj : latticeRank W=j := by
    rw [latticeRank_eq_finrank]
    simpa only [Fintype.card_fin] using finrank_span_eq_card hi
  refine ⟨hj,?_⟩
  let U (b : Fin (latticeRank W)) := X (Fin.cast hj b)
  have hu (b) : U b∈intPoints W := Submodule.subset_span ⟨Fin.cast hj b,rfl⟩
  choose T hT using fun b => exists_int_combination W (hu b)
  let B : Matrix (Fin (latticeRank W)) (Fin (latticeRank W)) ℤ := Matrix.of T
  have hInd : LinearIndependent ℚ (fun b=>intToRat (U b)) :=
    hi.comp (Fin.cast hj) (Fin.cast_injective hj)
  obtain ⟨τ,hτ⟩ := exists_plucker_ne_zero hInd
  have hdet : B.det≠0 := by
    intro hz
    apply hτ
    have hcomb : (fun b=>intToRat (U b)) =
        fun b c=>∑ d, ((B.map (Int.castRingHom ℚ)) b d)*intToRat (latticeBasis W d) c := by
      funext b c
      change ((U b c:ℤ):ℚ)=_
      rw [congrFun (hT b) c]
      push_cast
      rfl
    have hmap : (B.map (Int.castRingHom ℚ)).det=(B.det:ℚ) :=
      (RingHom.map_det (Int.castRingHom ℚ) B).symm
    rw [hcomb,plucker_matrix_mul,hmap,hz]
    simp
  have hle := wedgeNorm_le_of_int_combination A (B:=latticeBasis W) (U:=U) (T:=B)
    (fun b i=>congrFun (hT b) i) hdet
  exact hle.trans_eq (wedgeNorm_reindex hj (fun b=>A.mulVec (intToReal (X b))))

/-- Minors of the identity, including repeated column coordinates,
have absolute value at most one. -/
private theorem identity_minor {n j : ℕ} (σ τ : Fin j→Fin n) :
    |(((1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ τ).det)|≤1 := by
  let A : Matrix (Fin 0) (Fin n) ℝ := 0
  have hI : (1 : Matrix (Fin n) (Fin n) ℝ).IsTotallyUnimodular :=
    (Matrix.emptyRows_isTotallyUnimodular A).fromRows_one.submatrix Sum.inr id
  obtain ⟨v,hv⟩ := (Matrix.isTotallyUnimodular_iff _).mp hI j σ τ
  rw [←hv]
  cases v <;> norm_num

private theorem coordinate_upper {j k : ℕ} (σ : Fin j ↪ Fin (k+1)) {a s : ℝ} (ha : 0<a) (hs : 0<s) :
    ∃ W : Submodule ℚ (Fin (k+1)→ℚ), latticeRank W=j ∧
      latticeWedgeNorm (windingLattice a (fun _=>s) 0) W≤
        ∏ i,Fin.cons (α:=fun _=>ℝ) a (fun _ : Fin k=>s) (σ i) := by
  classical
  let X (b : Fin j) : Fin (k+1) → ℤ := Pi.single (σ b) (1:ℤ)
  let A := windingLattice a (fun _ : Fin k=>s) 0
  let c (i : Fin (k+1)) := Fin.cons (α:=fun _=>ℝ) a (fun _=>s) i
  have heq (b : Fin j) : intToRat (X b)=(Pi.basisFun ℚ (Fin (k+1))) (σ b) := by
    funext i
    by_cases h : i=σ b <;> simp [X,intToRat,Pi.basisFun_apply,h]
  have hi : LinearIndependent ℚ (fun b=>intToRat (X b)) := by
    simp_rw [heq]
    exact (Pi.basisFun ℚ (Fin (k+1))).linearIndependent.comp σ σ.injective
  obtain ⟨hj,hle⟩ := span_wedge_le A X hi
  refine ⟨_,hj,hle.trans (wedgeNorm_le ?_)⟩
  intro τ
  have hzero : Fin.cons (α:=fun _ : Fin (k+1)=>ℝ) 0 0=0 := by
    funext i
    induction i using Fin.cases <;> rfl
  have hm : (Matrix.of fun i b => A.mulVec (intToReal (X i)) (τ b))=
      Matrix.of (fun i b=>c (σ i)*((1 : Matrix (Fin (k+1)) (Fin (k+1)) ℝ).submatrix σ τ) i b) := by
    ext i b
    simp only [A,windingLattice,←Matrix.mulVec_mulVec,Matrix.mulVec_diagonal,Matrix.of_apply,
      shear_apply,shearVector,hzero,Pi.zero_apply,zero_mul,add_zero,submatrix_apply,Matrix.one_apply]
    by_cases h : τ b=σ i <;> simp [X,c,h,eq_comm]
  have hn : 0≤∏ i,c (σ i) := prod_nonneg fun i _ => by
    dsimp only [c]
    induction σ i using Fin.cases with
    | zero => exact ha.le
    | succ l => exact hs.le
  rw [plucker,hm,Matrix.det_mul_column,abs_mul,abs_of_nonneg hn]
  exact mul_le_of_le_one_right hn (identity_minor σ τ)

/-- For rank d+1 the universal subgroup test holds exactly when Q≤s^d.
The coordinate plane through the winding axis already forces necessity
at zero shear, for every proper rank as well as full rank. -/
theorem rank_floor_iff {d k : ℕ} (hd : d≤k) {s Q : ℝ} (hs : 1≤s) (hQ : 0<Q) :
    let ρ := 1/((k:ℝ)+1)
    (∀ y : Fin k→ℝ, ∀ W : Submodule ℚ (Fin (k+1)→ℚ), latticeRank W=d+1 →
      ρ≤latticeWedgeNorm (windingLattice (ρ/Q) (fun _=>s) y) W) ↔ Q≤s^d := by
  intro ρ
  have hρ : 0<ρ := by dsimp only [ρ]; positivity
  constructor
  · intro h
    let σ : Fin (d+1) ↪ Fin (k+1) := ⟨Fin.castLE (Nat.succ_le_succ hd),Fin.castLE_injective _⟩
    obtain ⟨W,hr,hw⟩ := coordinate_upper σ (div_pos hρ hQ) (zero_lt_one.trans_le hs)
    rw [axis_product _ _ σ σ.injective (show σ 0=0 from rfl),Nat.add_sub_cancel] at hw
    have H := (h 0 W hr).trans hw
    apply (mul_le_mul_iff_right₀ (div_pos hρ hQ)).mp
    simpa only [div_mul_cancel₀ _ hQ.ne'] using H
  · intro h y W hr
    exact high_rank_floor hs hQ y W (by simpa [hr] using h)

#print axioms rank_floor_iff
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.SubgroupRanks
