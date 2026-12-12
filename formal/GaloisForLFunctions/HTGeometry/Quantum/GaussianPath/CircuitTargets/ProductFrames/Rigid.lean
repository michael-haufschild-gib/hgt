import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitTargets.ProductFrames.Fields
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SparseWords.BoundedChange
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.HiddenRotatedMatchgateTube
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.ProductInputs.ArbitraryBases

/-! # Product rotations along a fixed path orbit

The total change of fields and bonds stays bounded by the largest
coupling times a constant. Local frame recovery transfers this to a
bound on the sum of the rotation angles away from singular triads. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ProductFrames
noncomputable section
open SpanningDensity.ProductInputs AccuracyScales.TenthPlateau

variable {n : ℕ}

def rotated (U : Node n → Frame) (u : PathShell n) : PathShell n :=
  WithLp.toLp 2 fun l => match l with
  | .inl (s,a) => (rotation (U s) *ᵥ field u s) a
  | .inr (e,(a,b)) => (rotation (U e.castSucc) * bond u e * (rotation (U e.succ))ᵀ) a b

theorem field_rotated (U : Node n → Frame) (u : PathShell n) (s : Node n) :
    field (rotated U u) s = rotation (U s) *ᵥ field u s := rfl

theorem bond_rotated (U : Node n → Frame) (u : PathShell n) (e : Edge n) :
    bond (rotated U u) e = rotation (U e.castSucc) * bond u e * (rotation (U e.succ))ᵀ := rfl

theorem triad_rotated (U : Node n → Frame) (u : PathShell n) (i : Fin n) :
    device (rotated U u) i = rotation (U i.succ.castSucc) * device u i := by
  rw [device,field_rotated,bond_rotated,field_rotated,bond_rotated,field_rotated,
    transpose_mul,transpose_mul,transpose_transpose,←Matrix.mul_assoc,Fin.succ_castSucc]
  exact triad_covariant ..

theorem conjugated (U : Node n → Frame) (u : PathShell n) :
    (basisUnitary U).val * pathHamiltonian u * star (basisUnitary U).val =
      pathHamiltonian (rotated U u) := by
  apply prodLocalMatrix_conj_pathHamiltonian (fun i => (U i).val) (fun i => rotation (U i))
    (fun i => (Unitary.mem_iff.mp (U i).2).2) (fun i => expansion (U i))
  · intro i a
    rfl
  · intro e a b
    change (bond (rotated U u) e) a b = _
    rw [bond_rotated]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => mul_right_comm _ _ _

def siteLoss (u v : PathShell n) (s : Node n) := ∑ a : Fin 3, |field u s a - field v s a|

def edgeLoss (u v : PathShell n) (e : Edge n) :=
  ∑ ab : Fin 3 × Fin 3, |bond u e ab.1 ab.2 - bond v e ab.1 ab.2|

def loss (u v : PathShell n) (i : Fin n) :=
  siteLoss u v i.castSucc.castSucc + siteLoss u v i.succ.castSucc + siteLoss u v i.succ.succ +
    edgeLoss u v i.castSucc + edgeLoss u v i.succ

private theorem site_nn (u v : PathShell n) (s : Node n) : 0 ≤ siteLoss u v s :=
  sum_nonneg fun _ _ => abs_nonneg _

private theorem edge_nn (u v : PathShell n) (e : Edge n) : 0 ≤ edgeLoss u v e :=
  sum_nonneg fun _ _ => abs_nonneg _

private theorem sum_inj {I J : Type} [Fintype I] [Fintype J] (f : J → ℝ)
    (h : ∀ j, 0 ≤ f j) (g : I → J) (hg : Function.Injective g) :
    ∑ i, f (g i) ≤ ∑ j, f j := by
  classical
  rw [←sum_image hg.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => h j

theorem total_loss (u v : PathShell n) :
    ∑ i, loss u v i ≤ 3 * ∑ l, |u l-v l| := by
  have hh : ∑ l, |u l-v l| = (∑ s, siteLoss u v s) + ∑ e, edgeLoss u v e := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
    rfl
  have h₀ := sum_inj _ (site_nn u v) (fun i : Fin n => i.castSucc.castSucc)
    ((Fin.castSucc_injective _).comp (Fin.castSucc_injective _))
  have h₁ := sum_inj _ (site_nn u v) (fun i : Fin n => i.succ.castSucc)
    ((Fin.castSucc_injective _).comp (Fin.succ_injective _))
  have h₂ := sum_inj _ (site_nn u v) (fun i : Fin n => i.succ.succ)
    ((Fin.succ_injective _).comp (Fin.succ_injective _))
  have h₃ := sum_inj _ (edge_nn u v) _ (Fin.castSucc_injective n)
  have h₄ := sum_inj _ (edge_nn u v) _ (Fin.succ_injective n)
  have h₅ : 0 ≤ ∑ e, edgeLoss u v e := sum_nonneg fun e _ => edge_nn _ _ _
  rw [hh]
  simp only [loss,sum_add_distrib]
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅]

theorem local_losses (u v : PathShell n) (i : Fin n) :
    0 ≤ loss u v i ∧ siteLoss u v i.castSucc.castSucc ≤ loss u v i ∧
      siteLoss u v i.succ.castSucc ≤ loss u v i ∧ siteLoss u v i.succ.succ ≤ loss u v i ∧
      edgeLoss u v i.castSucc ≤ loss u v i ∧ edgeLoss u v i.succ ≤ loss u v i := by
  unfold loss
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [site_nn u v i.castSucc.castSucc,site_nn u v i.succ.castSucc,
      site_nn u v i.succ.succ,edge_nn u v i.castSucc,edge_nn u v i.succ]

theorem local_spin (u : PathShell n) (U : Node n → Frame) (i : Fin n)
    {b r : ℝ} (hb : 1 ≤ b) (hu : ∀ l, |u l| ≤ b)
    (hr : 0 < r) (hi : r ≤ |(device u i).det|) :
    ‖(U i.succ.castSucc).val - center (U i.succ.castSucc) • (1:Spin)‖ ≤
      3240*b^5*loss u (rotated U u) i/r := by
  let v := rotated U u
  have hF (s : Node n) (a) : |field u s a| ≤ b := hu _
  have hB (e : Edge n) (a b') : |bond u e a b'| ≤ b := hu _
  have hV (s : Node n) (a) : |field v s a| ≤ 3*b := by
    change |(rotation (U s) *ᵥ field u s) a| ≤ _
    simpa only [one_mul] using mv_bound (entry_bound (U s)) (hF s) a
  have hs (s : Node n) (a) : |field u s a-field v s a| ≤ siteLoss u v s :=
    single_le_sum (f:=fun j => |field u s j - field v s j|) (fun _ _ => abs_nonneg _) (mem_univ a)
  have he (e : Edge n) (a b') : |bond u e a b'-bond v e a b'| ≤ edgeLoss u v e :=
    single_le_sum (f:=fun j : Fin 3 × Fin 3 => |bond u e j.1 j.2-bond v e j.1 j.2|)
      (fun _ _ => abs_nonneg _) (mem_univ (a,b'))
  obtain ⟨hd,h₀,h₁,h₂,h₃,h₄⟩ := local_losses u v i
  apply spin_control hr hi hb
  · exact triad_bound hb (hF _) (hB _) (hF _) (fun a c => hB _ c a) (hF _)
  · rw [←triad_rotated]
    exact triad_change hb hd (hB _) (hV _) (fun a c => hB _ c a) (hV _)
      (fun a => (hs _ a).trans h₁) (fun a c => (he _ a c).trans h₄)
      (fun a => (hs _ a).trans h₂) (fun a c => (he _ c a).trans h₃) (fun a => (hs _ a).trans h₀)

#print axioms local_spin
#print axioms conjugated
#print axioms total_loss

end
end GaloisForLFunctions.HTGeometry.ProductFrames
