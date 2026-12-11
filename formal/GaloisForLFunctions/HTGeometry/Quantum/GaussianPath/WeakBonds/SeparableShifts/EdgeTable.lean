import Mathlib.LinearAlgebra.UnitaryGroup
import GaloisForLFunctions.HTGeometry.PathShellDelayFloor
import GaloisForLFunctions.HTGeometry.LocalMatrixTensorFactorization
import GaloisForLFunctions.HTGeometry.EternityObservableHorizonLaw
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliRotations

/-! # The nine separable entries of a bond in any product energy basis -/

namespace GaloisForLFunctions.HTGeometry.WeakBonds.SeparableShifts
noncomputable section
open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

private abbrev Cfg (ι : Type*) := ι → Bool
private abbrev Local (S : Finset ι) := Cfg S
private abbrev Rest (S : Finset ι) := Cfg {i : ι // i ∉ S}

/-- Splitting a Pauli word across a wire cut gives precisely the two restricted
words, including cuts through its support. -/
theorem split_pauli_word {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (w : ι → Option (Fin 3)) :
    let e := configurationSplitEquiv (fun _ : ι => Bool) S
    Matrix.reindex e e (finitePauliMatrix w) =
      finitePauliMatrix (fun i : S => w i) ⊗ₖ finitePauliMatrix (fun i : {t // t ∉ S} => w i) := by
  intro e
  ext ⟨x,y⟩ ⟨u,v⟩
  let f (i : ι) := boolPauliOptionEntry (w i) (e.symm (x,y) i,e.symm (u,v) i)
  change (∏ i, f i) = _ * _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i∈S) f]
  congr 1
  · unfold finitePauliMatrix
    rw [show Subtype.fintype (fun i : ι => i∈S)=Finset.Subtype.fintype S from Subsingleton.elim _ _]
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [f,e,configurationSplitEquiv,Equiv.coe_fn_symm_mk]
    simp only [dif_pos i.property]
  · unfold finitePauliMatrix
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [f,e,configurationSplitEquiv,Equiv.coe_fn_symm_mk]
    simp only [dif_neg i.property]

private theorem bounded_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup (Cfg ι) ℂ) (w : ι → Option (Fin 3)) :
    ∃ a : Cfg ι → ℝ, (∀ x, |a x| ≤ 1) ∧
      ∀ x, (star U.val * finitePauliMatrix w * U.val) x x = (a x:ℂ) := by
  let M := star U.val * finitePauliMatrix w * U.val
  have hM : star M = M := by
    simp only [M,star_mul,star_star,(finitePauliMatrix_isHermitian w).isSelfAdjoint.star_eq,mul_assoc]
  have hn : ‖M‖=1 := by
    dsimp only [M]
    rw [CStarRing.norm_mul_mem_unitary _ U.property,
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem U.property),norm_finitePauliMatrix]
  refine ⟨fun x => (M x x).re,fun x => ?_,fun x => ?_⟩
  · exact (Complex.abs_re_le_norm _).trans ((norm_entry_le_l2_opNorm M x x).trans_eq hn)
  · have hj := congrArg (fun X : Matrix (Cfg ι) (Cfg ι) ℂ => X x x) hM
    change star (M x x) = M x x at hj
    exact (Complex.conj_eq_iff_re.mp hj).symm

/-- In particular the physical seam's first-order energy shift is a sum of
nine rank-one real tables. Every endpoint readout lies in [-1,1]. -/
theorem edge_diagonal_table {n : ℕ} (u : PathShell n) (e : Fin (n+1))
    (S : Finset (Fin (n+2))) (U : Matrix.unitaryGroup (Local S) ℂ) (V : Matrix.unitaryGroup (Rest S) ℂ) :
    let split := configurationSplitEquiv (fun _ : Fin (n+2) => Bool) S
    let M := Matrix.reindex split split (edgePart u e)
    let W := U.val ⊗ₖ V.val
    ∃ (a : Fin 3 × Fin 3 → Local S → ℝ) (b : Fin 3 × Fin 3 → Rest S → ℝ),
      (∀ i x, |a i x| ≤ 1) ∧ (∀ i y, |b i y| ≤ 1) ∧ ∀ x y,
      (star W*M*W) (x,y) (x,y) = ((∑ i, u (.inr (e,i))*a i x*b i y : ℝ):ℂ) := by
  intro split M W
  let L (i : Fin 3 × Fin 3) (s : S) := couplingWord e i s
  let R (i : Fin 3 × Fin 3) (s : {j // j∉S}) := couplingWord e i s
  choose a ha hA using fun i => bounded_diagonal U (L i)
  choose b hb hB using fun i => bounded_diagonal V (R i)
  refine ⟨a,b,ha,hb,fun x y => ?_⟩
  have hM : M = ∑ i : Fin 3 × Fin 3, ((u (.inr (e,i)):ℝ):ℂ) •
      (finitePauliMatrix (L i) ⊗ₖ finitePauliMatrix (R i)) := by
    change Matrix.reindexAlgEquiv ℂ ℂ split (edgePart u e) = _
    rw [edgePart,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    exact congrArg (fun Z => ((u (.inr (e,i)):ℝ):ℂ) • Z) (split_pauli_word S (couplingWord e i))
  rw [hM,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  have ht : star W*(finitePauliMatrix (L i) ⊗ₖ finitePauliMatrix (R i))*W =
      (star U.val*finitePauliMatrix (L i)*U.val) ⊗ₖ (star V.val*finitePauliMatrix (R i)*V.val) := by
    change Matrix.conjTranspose (U.val ⊗ₖ V.val) *
      (finitePauliMatrix (L i) ⊗ₖ finitePauliMatrix (R i)) * (U.val ⊗ₖ V.val) = _
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      Matrix.star_eq_conjTranspose U.val,Matrix.star_eq_conjTranspose V.val]
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,ht,
    Matrix.kronecker_apply,hA i x,hB i y,Complex.ofReal_mul,Complex.ofReal_mul,mul_assoc]

#print axioms edge_diagonal_table
end
end GaloisForLFunctions.HTGeometry.WeakBonds.SeparableShifts
