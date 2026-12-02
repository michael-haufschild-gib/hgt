import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.PassiveWires.GeneratorWalk
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.PassiveWires.TraceWidth
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.PassiveWires.FlipSteps
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.PassiveWires.SheetFloor

/-! # A uniform circuit obstruction on arbitrary untouched sites -/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.PassiveWires
open AntipodalError SpinPackets
noncomputable section
variable {n : ℕ}
private abbrev Bits (K : ℕ) := Fin K→Bool

/-- Only the number and size of the incident coefficients enter the
error. No buffer between the circuit and the frozen sites is needed. -/
theorem passive_floor (u : PathShell n) (F : Finset (Fin (n+2))) (t : ℝ) {M : ℝ}
    (hM : 0≤M) (hh : ∀ i∈F, ∀ l∈pathIncidentLabels i, |u l|≤M)
    (ht : 0<t) (hturn : π<t*∑ i∈F, |u (.inl (i,2))|)
    (Y : Matrix (Bits (n+2)) (Bits (n+2)) ℂ) (hY : Y∈unitary _) (hs : IsSiteSupported Fᶜ Y) :
    deficit (unitaryEvolution (pathHamiltonian u) t) Y ≤
      t*(sqrt 21*‖incidentShell u F‖+42*M) := by
  classical
  let S := Fᶜ
  let H := pathHamiltonian u
  obtain ⟨b,hb⟩ := opposite_trace_width u S
  let cfg (j : ℕ) (i : Fin (n+2)) := if i.val<j then !(b i) else b i
  let W (j : ℕ) : selfAdjoint (Matrix (S→Bool) (S→Bool) ℂ) :=
    ⟨compressed S (cfg j) H,((isSelfAdjoint_pathHamiltonian u).isHermitian.submatrix _).isSelfAdjoint⟩
  have hstart : cfg 0=b := by funext i; simp [cfg]
  have hend : cfg (n+2)=(fun i => !(b i)) := by funext i; simp [cfg,i.isLt]
  have hdiff : (W 0).val.trace.re-(W (n+2)).val.trace.re=
      (Fintype.card (S→Bool):ℝ)*(2*∑ i∈F, |u (.inl (i,2))|) := by
    simpa only [W,hstart,hend,S,compl_compl,H] using hb
  let L := t*(42*M)
  have hstep (j : ℕ) (hj : j<n+2) : |t| *‖(W (j+1)).val-(W j).val‖≤L := by
    let i : Fin (n+2) := ⟨j,hj⟩
    have he (k : Fin (n+2)) (hne : k≠i) : cfg (j+1) k=cfg j k := by
      have h : k.val≠j := fun h => hne (Fin.ext h)
      simp only [cfg,show k.val<j+1 ↔ k.val<j by omega]
    rw [abs_of_pos ht]
    apply mul_le_mul_of_nonneg_left _ ht.le
    by_cases hi : i∈F
    · exact compressed_single_flip u S i _ _ (by simpa only [S,notMem_compl] using hi) he hM (hh i hi)
    · have hfill : fill S (cfg (j+1))=fill S (cfg j) := by
        funext x k
        by_cases hk : k∈S
        · simp [fill,hk]
        · have hn : k≠i := fun h => hk (h ▸ mem_compl.mpr hi)
          simp [fill,hk,he k hn]
      change ‖H.submatrix (fill S (cfg (j+1))) _-H.submatrix (fill S (cfg j)) _‖≤_
      rw [hfill,sub_self,norm_zero]
      positivity
  have hd : 0<(Fintype.card (S→Bool):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hwind : 2*((Fintype.card (S→Bool):ℝ)*π) < |t*((W (n+2)).val.trace.re-(W 0).val.trace.re)| := by
    rw [abs_mul,abs_of_pos ht,abs_sub_comm,hdiff,abs_of_nonneg (by positivity)]
    nlinarith only [mul_lt_mul_of_pos_left hturn hd]
  obtain ⟨Q,hQ⟩ := active_unitary S hs hY
  obtain ⟨j,_,hj⟩ := walk_antipode W (n+2) t L Q hstep hwind
  have hf := sheet_floor u S t Q (cfg j)
  rw [←hQ] at hf
  rw [abs_of_pos ht,show Sᶜ=F from compl_compl F] at hf
  change deficit (unitaryEvolution (pathHamiltonian u) t) Y ≤ _ at hf
  exact hf.trans ((add_le_add le_rfl hj).trans_eq (by dsimp only [L]; ring))

#print axioms passive_floor
end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.PassiveWires
