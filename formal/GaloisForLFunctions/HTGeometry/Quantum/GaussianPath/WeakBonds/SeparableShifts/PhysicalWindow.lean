import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.WeakBonds.SeparableShifts.Increment
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.WeakBonds.SeparableShifts.PlacedEdge
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.WeakBonds.SeparableShifts.CarrierBlocks
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.WeakBonds.SeparableShifts.WindowError
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.WeakBonds.NearDiagonal.BlockMergers.Physical.FinalSeam
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.SeparablePhases.Budget

/-! # Doubly exponential compilation window for a physical weak seam -/

namespace GaloisForLFunctions.HTGeometry.WeakBonds.SeparableShifts
noncomputable section
open _root_.Matrix Finset Real FirstAscent.ThermodynamicEdges NearDiagonal.BlockMergers
open Subregister SeparablePhases DiagonalSynthesis.MultiplexedPhases
open scoped Matrix.Norms.L2Operator
open private diagonal_spacing from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.WeakBonds.NearDiagonal.BlockMergers.Physical.FinalSeam

private theorem deformed_spacing {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (W : Matrix.unitaryGroup I ℂ)
    (d e : I → ℝ) (hform : H=W.val*diagonal (fun i => (d i:ℂ))*star W.val)
    {A : ℝ} (hA : 0<A) (hsep : ∀ i j, i≠j → 2*A≤|e i-e j|)
    (hnear : ‖diagonal (fun i => (e i:ℂ))-H‖ < (2*A)/4) :
    ∀ i j, i≠j → A≤|d i-d j| := by
  have hlevels (i : I) : (e i:ℂ)∈spectrum ℂ (diagonal fun j => (e j:ℂ)) := by
    rw [spectrum_diagonal]
    exact ⟨i,rfl⟩
  have hgap := stable_spacing _ H hH e hlevels (mul_pos two_pos hA) hsep hnear
  refine diagonal_spacing (Equiv.refl I) W d hH.eigenvalues ?_ hA ?_
  · intro i
    rw [←hform,hH.spectrum_eq_image_range]
    exact ⟨_,⟨i,rfl⟩,rfl⟩
  · simpa only [show 2*A/2=A by ring] using hgap

/-- A square-root-width seam can be dephased to nine separable energy shifts.
Each is synthesized through the angular horizon allowed by its bit precision. -/
theorem physical_window (l r q : ℕ) (x : PathLabel (l+r+2) → ℝ) (T : ℝ)
    (hT : 1≤T) (hq : T≤(2:ℝ)^q) :
    let n := l+r+2
    let K := n+2
    let A := (1:ℝ)/3^K
    let M : ℝ := Fintype.card (PathLabel n)
    let ρ := seamFraction/(M*3^K)
    let edge : Fin (n+1) := ⟨l+1,by dsimp only [n]; omega⟩
    (∀ i, |x i-sepCarrier n A 0 i| ≤ρ) → (∀ j, |x (.inr (edge,j))| ≤ρ/sqrt T) →
    ∀ t : ℝ, |t| ≤T → HasProjectiveCircuitApproximation K (1/100)
      (bondCost (l+2) (r+2) q)
      (unitaryEvolution (pathHamiltonian (WithLp.toLp 2 x : PathShell n)) t) := by
  classical
  intro n K A M ρ edge hcube hseam t ht
  let u := (WithLp.toLp 2 x : PathShell n)
  let w := sepCarrier n A 0
  let E := edgePart u edge
  let H := blockSum l r x
  let Z := pathHamiltonian w
  let S := intervalWires K 0 (l+2)
  let R := intervalWires K (l+2) (r+2)
  have hd : Disjoint S R := by
    apply Finset.disjoint_left.mpr
    intro i h₁ h₂
    have hL := (mem_filter.mp h₁).2.2
    have hR := (mem_filter.mp h₂).2.1
    omega
  let el := numberWires (B:=0) (m:=l) (n:=n) (by dsimp only [n]; omega)
  let er := numberWires (B:=l+2) (m:=r) (n:=n) (by dsimp only [n]; omega)
  have hM : 9≤M := by
    have h : 9 ≤ Fintype.card (PathLabel n) := by
      simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
      omega
    dsimp only [M]
    exact_mod_cast h
  have hA : 0<A := by dsimp only [A]; positivity
  have hA₁ : A≤1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have hρ : 0<ρ := div_pos seamFraction_pos (mul_pos (by linarith) (by positivity))
  have heq : M*ρ=seamFraction*A := by
    dsimp only [ρ,A]
    field_simp [ne_of_gt (by linarith : 0<M)]
  have hrM : ρ≤M*ρ := le_mul_of_one_le_left hρ.le (by linarith)
  have hrA := hrM.trans_eq heq
  have hsmall : 2*(M*ρ)≤A := by
    rw [heq]
    nlinarith only [mul_le_mul_of_nonneg_right seamFraction_small hA.le,hA.le]
  obtain ⟨U,a,ha,hU⟩ := child_frame (k:=0) (m:=l) (n:=n) (by dsimp only [n]; omega)
    x hA hρ hcube hsmall
  obtain ⟨V,b,hb,hV⟩ := child_frame (k:=l+2) (m:=r) (n:=n) (by dsimp only [n]; omega)
    x hA hρ hcube hsmall
  let W := productFrame el er U V
  let bits (y : OutsideConfiguration (fun _ : Fin K => Bool) S) (i : Fin (r+2)) : Bool :=
    y ⟨(er i).val,fun hs => Finset.disjoint_left.mp hd hs (er i).property⟩
  let d (i : Config K) := a (blockSplit el i).1+b (bits (blockSplit el i).2)
  have hH : H=W.val*diagonal (fun i => (d i:ℂ))*star W.val := by
    exact (congrArg₂ (· + ·) (congrArg (place el) ha) (congrArg (place er) hb)).trans
      (product_frame_diagonal el er hd U V a b)
  have hrestore : pathHamiltonian u=H+E := restore_edge l r x
  have hcut := seam_error l r x hseam
  change ‖H-pathHamiltonian u‖≤9*(ρ/sqrt T) at hcut
  have he : ‖E‖≤9*(ρ/sqrt T) := by
    simpa only [hrestore,sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg] using hcut
  have hsqrt := one_le_sqrt.mpr hT
  have hspos : 0<sqrt T := zero_lt_one.trans_le hsqrt
  have hzn : ‖Z-H‖ < (2*A)/4 := by
    have hp := NearDiagonal.coordinate_norm_bound u w hcube
    change ‖pathHamiltonian u-Z‖≤M*ρ at hp
    have hcut' : ‖pathHamiltonian u-H‖≤9*ρ := (norm_sub_rev _ _).le.trans
      (hcut.trans (mul_le_mul_of_nonneg_left (div_le_self hρ.le hsqrt) (by norm_num)))
    apply (norm_sub_le_norm_sub_add_norm_sub _ (pathHamiltonian u) _).trans_lt
    rw [norm_sub_rev Z _]
    have h9 := mul_le_mul_of_nonneg_right hM hρ.le
    have hβ := mul_le_mul_of_nonneg_right seamFraction_small hA.le
    linarith only [hp,hcut',h9,heq,hβ,hA]
  have hherm : H.IsHermitian := by
    have h := (isSelfAdjoint_pathHamiltonian u).sub (isSelfAdjoint_edgePart u edge)
    rwa [hrestore,add_sub_cancel_right] at h
  have hz : Z=diagonal (fun i => (pathDiagEnergy w i:ℂ)) :=
    pathHamiltonian_eq_diagonal w (sepCarrier_offDiag _ _)
  have hactual := deformed_spacing H hherm W d (pathDiagEnergy w) hH hA
    (fun i j hij => by
      simpa only [mul_zero,zero_mul,sub_zero] using
        abs_sub_pathDiagEnergy_sepCarrier_ge (n:=n) (A:=A) (b:=0) hA.le le_rfl hij)
    (hz ▸ hzn)
  obtain ⟨α,β,hα,hβ,hetable⟩ := placed_edge_table u edge el er hd U V
  have hinc := dephased_increment el (by omega) (by dsimp only [K,n]; omega) W E
    (isSelfAdjoint_edgePart u edge) a (b ∘ bits) α β hα hβ _ hseam hA hetable hactual t q
  have hframe : ‖W.val-1‖≤8*sqrt packConstant*seamFraction := by
    have hh := child_frame_radius hA hrM heq
    exact (product_frame_distance el er U V).trans (by linarith only [hU.trans hh,hV.trans hh])
  have hev : ‖E‖*sqrt T≤9*ρ := (le_div_iff₀ hspos).mp (he.trans_eq (by ring))
  have hw := window_error hA hA₁ hρ.le hrA hframe (norm_nonneg E) hsqrt hev (abs_nonneg t)
    (ht.trans_eq (Real.sq_sqrt (by linarith only [hT])).symm) (by positivity : 0<(2:ℝ)^q) (ht.trans hq)
  have hsc : S.card=l+2 := by simpa only [Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr el).symm
  have hrc : Sᶜ.card=r+2 := by rw [Finset.card_compl,Fintype.card_fin,hsc]; dsimp only [K,n]; omega
  obtain ⟨z,hz',C,hC,fit⟩ := hinc
  change C.gateCount ≤ 3*2^S.card+3*2^Sᶜ.card+
    9*(3*2^Sᶜ.card+q*readoutCost (l+2) Sᶜ.card) at hC
  rw [hsc,hrc] at hC
  refine ⟨z,hz',C,hC,?_⟩
  rw [hrestore,hH]
  exact fit.trans hw

#print axioms physical_window
end
end GaloisForLFunctions.HTGeometry.WeakBonds.SeparableShifts
