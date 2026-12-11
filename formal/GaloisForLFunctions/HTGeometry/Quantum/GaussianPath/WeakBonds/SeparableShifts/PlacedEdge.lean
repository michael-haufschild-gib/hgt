import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.WeakBonds.SeparableShifts.EdgeTable
import GaloisForLFunctions.HTGeometry.FiniteUnitaryHaarReindex
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Subregister.ProductBasis
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.SeparablePhases.BlockPermutation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.DisjointSites
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Subregister.ApproximateProduct

/-! # Physical block eigenbases and the nine boundary readouts -/

namespace GaloisForLFunctions.HTGeometry.WeakBonds.SeparableShifts
noncomputable section
open _root_.Matrix Subregister DiagonalSynthesis DiagonalSynthesis.MultiplexedPhases SeparablePhases
open scoped Kronecker Matrix.Norms.L2Operator
open private placed_unitary place_star place_diagonal localConfig from
  GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Subregister.ProductBasis
open private unitary_right_factor from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.DisjointSites
open private place_sub from GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Subregister.ApproximateProduct

variable {K m n : ℕ} {S T : Finset (Fin K)}

/-- Independent block changes of basis act unitarily on the full register. -/
def productFrame (e : Fin m ≃ S) (f : Fin n ≃ T)
    (U : unitaryGroup (Config m) ℂ) (V : unitaryGroup (Config n) ℂ) :
    unitaryGroup (Config K) ℂ :=
  ⟨place e U.val*place f V.val,mul_mem (placed_unitary e U) (placed_unitary f V)⟩

theorem product_frame_distance (e : Fin m ≃ S) (f : Fin n ≃ T)
    (U : unitaryGroup (Config m) ℂ) (V : unitaryGroup (Config n) ℂ) :
    ‖(productFrame e f U V).val-1‖ ≤ ‖U.val-1‖+‖V.val-1‖ := by
  have hone {k : ℕ} {A : Finset (Fin K)} (g : Fin k ≃ A) : place g 1 = 1 := (placeHom g).map_one
  have hx : (productFrame e f U V).val-1 =
      place e (U.val-1)*place f V.val+place f (V.val-1) := by
    change place e U.val*place f V.val-1=_
    rw [place_sub,place_sub,hone e,hone f,sub_mul,one_mul]; abel
  rw [hx]
  exact (norm_add_le _ _).trans_eq (by rw [CStarRing.norm_mul_mem_unitary _ (placed_unitary f V),
    norm_place,norm_place])

private theorem two_block_intertwiner {R : Type*} [Ring R] [StarRing R]
    (X Y A B : R) (hx : star X*X=1) (hy : star Y*Y=1)
    (ha : A*Y=Y*A) (hb : B*X=X*B) (hxy : Y*X=X*Y) :
    (X*A*star X+Y*B*star Y)*(X*Y)=(X*Y)*(A+B) := by
  rw [add_mul,mul_add]
  apply congrArg₂ (· + ·)
  · calc _ = (X*A)*(star X*X)*Y := by simp only [mul_assoc]
         _ = _ := by rw [hx,mul_one,mul_assoc,ha,←mul_assoc]
  · calc _ = (Y*B*star Y)*(Y*X) := by rw [hxy]
         _ = (Y*B)*(star Y*Y)*X := by simp only [mul_assoc]
         _ = _ := by rw [hy,mul_one,mul_assoc,hb,←mul_assoc,hxy]

/-- Conjugating the sum of two disjoint local generators by their placed
eigenbases retains the original left and right wire labels. -/
theorem product_frame_diagonal (e : Fin m ≃ S) (f : Fin n ≃ T) (hd : Disjoint S T)
    (U : unitaryGroup (Config m) ℂ) (V : unitaryGroup (Config n) ℂ)
    (a : Config m → ℝ) (b : Config n → ℝ) :
    let D := diagonal fun x : Config K =>
      ((a (fun i => x (e i).val)+b (fun j => x (f j).val):ℝ):ℂ)
    let W := (productFrame e f U V).val
    place e (U.val*diagonal (fun i => (a i:ℂ))*star U.val) +
      place f (V.val*diagonal (fun j => (b j:ℂ))*star V.val) = W*D*star W := by
  intro D W
  let A := place e (diagonal fun i => (a i:ℂ))
  let B := place f (diagonal fun j => (b j:ℂ))
  let X := place e U.val
  let Y := place f V.val
  have hD : D=A+B := by
    dsimp only [A,B]
    rw [place_diagonal,place_diagonal,Matrix.diagonal_add]
    exact congrArg diagonal (funext fun x => Complex.ofReal_add _ _)
  have commute (P : Register m) (Q : Register n) : Commute (place e P) (place f Q) :=
    commute_of_isSiteSupported_disjoint hd (isSiteSupported_liftLocalMatrix _ _)
      (isSiteSupported_liftLocalMatrix _ _)
  have hAY := (commute (diagonal fun i => (a i:ℂ)) V.val).eq
  have hBX := (commute U.val (diagonal fun j => (b j:ℂ))).symm.eq
  have hYX := (commute U.val V.val).symm.eq
  have hXX := (Unitary.mem_iff.mp (placed_unitary e U)).1
  have hYY := (Unitary.mem_iff.mp (placed_unitary f V)).1
  have hmap {k : ℕ} {R : Finset (Fin K)} (j : Fin k ≃ R) (P Q : Register k) :
      place j (P*Q)=place j P*place j Q := (placeHom j).map_mul ..
  have hmul :
      (place e (U.val*diagonal (fun i => (a i:ℂ))*star U.val) +
       place f (V.val*diagonal (fun j => (b j:ℂ))*star V.val))*W=W*D := by
    rw [hD,hmap e,hmap e,hmap f,hmap f,place_star,place_star]
    exact two_block_intertwiner X Y A B hXX hYY hAY hBX hYX
  let Q := place e (U.val*diagonal (fun i => (a i:ℂ))*star U.val)+
    place f (V.val*diagonal (fun j => (b j:ℂ))*star V.val)
  change Q=W*D*star W
  have hw : W*star W=1 := (Unitary.mem_iff.mp (productFrame e f U V).property).2
  calc Q = Q*(W*star W) := by rw [hw,mul_one]
       _ = (Q*W)*star W := (mul_assoc ..).symm
       _ = _ := congrArg (· * star W) hmul

private theorem right_factor {K n : ℕ} {S T : Finset (Fin K)}
    (f : Fin n ≃ T) (hd : Disjoint S T) (V : unitaryGroup (Config n) ℂ) :
    let E := configurationSplitEquiv (fun _ : Fin K => Bool) S
    ∃ B : unitaryGroup (OutsideConfiguration (fun _ : Fin K => Bool) S) ℂ,
      Matrix.reindexAlgEquiv ℂ ℂ E (place f V.val) = (1 : Matrix _ _ ℂ) ⊗ₖ B.val := by
  intro E
  let β := Equiv.arrowCongr f (Equiv.refl Bool)
  let B := liftLocalMatrixOutsideDisjoint (A:=fun _ : Fin K => Bool) hd
    (Matrix.reindexAlgEquiv ℂ ℂ β V.val)
  have hR : Matrix.reindexAlgEquiv ℂ ℂ E (place f V.val) = (1 : Matrix _ _ ℂ) ⊗ₖ B :=
    reindex_liftLocalMatrix_disjoint_eq_one_kronecker (A:=fun _ : Fin K => Bool) hd _
  have hB : B∈unitary _ := by
    apply unitary_right_factor (I := LocalConfiguration (fun _ : Fin K => Bool) S)
    rw [←hR]
    exact (unitaryGroupReindex E ⟨_,placed_unitary f V⟩).property
  exact ⟨⟨B,hB⟩,hR⟩

private theorem split_product_frame (e : Fin m ≃ S) (f : Fin n ≃ T) (hd : Disjoint S T)
    (U : unitaryGroup (Config m) ℂ) (V : unitaryGroup (Config n) ℂ) :
    let E := configurationSplitEquiv (fun _ : Fin K => Bool) S
    ∃ (A : unitaryGroup (LocalConfiguration (fun _ : Fin K => Bool) S) ℂ)
      (B : unitaryGroup (OutsideConfiguration (fun _ : Fin K => Bool) S) ℂ),
      Matrix.reindexAlgEquiv ℂ ℂ E (productFrame e f U V).val=A.val ⊗ₖ B.val := by
  intro E
  let A := unitaryGroupReindex (Equiv.arrowCongr e (Equiv.refl Bool)) U
  have hL : Matrix.reindexAlgEquiv ℂ ℂ E (place e U.val)=A.val ⊗ₖ (1 : Matrix _ _ ℂ) :=
    reindex_liftLocalMatrix_eq_kronecker_one S _
  obtain ⟨B,hB⟩ := right_factor f hd V
  refine ⟨A,B,?_⟩
  change Matrix.reindexAlgEquiv ℂ ℂ E (place e U.val*place f V.val)=_
  rw [map_mul,hL,hB,←Matrix.mul_kronecker_mul,mul_one,one_mul]

private theorem reindex_diagonal_entry {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (W V : Matrix I I ℂ) (x : I) :
    let Φ := Matrix.reindexAlgEquiv ℂ ℂ e
    (star (Φ W)*Φ V*Φ W) (e x) (e x)=(star W*V*W) x x := by
  intro Φ
  rw [show star (Φ W)=Φ (star W) from rfl,←map_mul,←map_mul]
  simp only [Φ,Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]

/-- The actual seam, conjugated by the two physical block bases, has nine
bounded separable diagonal readouts directly on the original register. -/
theorem placed_edge_table {k m n : ℕ} {S T : Finset (Fin (k+2))}
    (u : PathShell k) (edge : Fin (k+1)) (e : Fin m ≃ S) (f : Fin n ≃ T)
    (hd : Disjoint S T) (U : unitaryGroup (Config m) ℂ) (V : unitaryGroup (Config n) ℂ) :
    let W := (productFrame e f U V).val
    ∃ (a : Fin 3 × Fin 3 → Config m → ℝ)
      (b : Fin 3 × Fin 3 → OutsideConfiguration (fun _ : Fin (k+2) => Bool) S → ℝ),
      (∀ i x, |a i x| ≤ 1) ∧ (∀ i y, |b i y| ≤ 1) ∧ ∀ x,
      (star W*edgePart u edge*W) x x = ((∑ i, u (.inr (edge,i))*a i (blockSplit e x).1*
        b i (blockSplit e x).2 : ℝ):ℂ) := by
  intro W
  let E := configurationSplitEquiv (fun _ : Fin (k+2) => Bool) S
  let α := Equiv.arrowCongr e (Equiv.refl Bool)
  obtain ⟨A,B,hW⟩ := split_product_frame e f hd U V
  obtain ⟨a,b,ha,hb,hdiag⟩ := edge_diagonal_table u edge S A B
  refine ⟨fun i y => a i (α y),b,fun i y => ha i _,hb,fun x => ?_⟩
  have hs : α (blockSplit e x).1=(E x).1 := α.apply_symm_apply _
  simp only [hs]
  have hx := reindex_diagonal_entry E W (edgePart u edge) x
  change Matrix.reindexAlgEquiv ℂ ℂ E W=A.val ⊗ₖ B.val at hW
  change (star (Matrix.reindexAlgEquiv ℂ ℂ E W)*Matrix.reindexAlgEquiv ℂ ℂ E (edgePart u edge)*
    Matrix.reindexAlgEquiv ℂ ℂ E W) (E x) (E x)=(star W*edgePart u edge*W) x x at hx
  rw [hW] at hx
  exact hx.symm.trans (hdiag (E x).1 (E x).2)

#print axioms product_frame_distance
#print axioms product_frame_diagonal
#print axioms placed_edge_table
end
end GaloisForLFunctions.HTGeometry.WeakBonds.SeparableShifts
