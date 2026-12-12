import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.MomentVolume.Separator
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.MomentVolume.Area

/-! # Jacobian of a slice of the even moments

The divided differences extend continuously to coincident inputs.
This gives the derivative and local injectivity without a spectral
gap condition. -/

open Matrix Finset MvPolynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
noncomputable section
variable {D d : ℕ}
open Set MeasureTheory Filter Topology
open scoped ENNReal

private def asMap (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Inputs d →L[ℝ] Inputs d) where
  toFun A := A.toLin'.toContinuousLinearMap
  map_add' A B := by
    ext x i
    change ((A+B)*ᵥx) i = (A*ᵥx) i+(B*ᵥx) i
    rw [add_mulVec,Pi.add_apply]
  map_smul' r A := by
    ext x i
    change ((r • A)*ᵥx) i = r • (A*ᵥx) i
    rw [smul_mulVec,Pi.smul_apply]

private def slope (H : Mat D) (Z : Fin d → Mat D) (x y : Inputs d) :=
  asMap d ((secant (affine H Z x) (affine H Z y) Z).map Complex.re)

private theorem continuous_affine (H : Mat D) (Z : Fin d → Mat D) : Continuous (affine H Z) := by
  unfold affine
  exact continuous_const.add (continuous_finsetSum _ fun i _ =>
    (Complex.continuous_ofReal.comp (continuous_apply i)).smul continuous_const)

private theorem continuous_secant (H : Mat D) (Z : Fin d → Mat D) :
    Continuous (fun p : Inputs d × Inputs d => secant (affine H Z p.1) (affine H Z p.2) Z) := by
  apply continuous_matrix
  intro i j
  simp only [secant,Matrix.of_apply,insertions]
  apply continuous_finsetSum
  intro k _
  exact ((((continuous_affine H Z).comp continuous_fst).pow _).mul continuous_const |>.mul
    (((continuous_affine H Z).comp continuous_snd).pow k)).matrix_trace

private theorem continuous_slope (H : Mat D) (Z : Fin d → Mat D) (y : Inputs d) :
    Continuous (fun x => slope H Z x y) := by
  change Continuous (asMap d ∘ fun x => (secant (affine H Z x) (affine H Z y) Z).map Complex.re)
  apply (asMap d).continuous_of_finiteDimensional.comp
  apply continuous_matrix
  intro i j
  have h := (continuous_secant H Z).comp
    (continuous_id.prodMk (continuous_const (y:=y)))
  exact Complex.continuous_re.comp (h.matrix_elem i j)

def moments (H : Mat D) (Z : Fin d → Mat D) (x : Inputs d) :=
  observable d (affine H Z x)

private theorem difference (H : Mat D) (Z : Fin d → Mat D) (x y : Inputs d) :
    moments H Z x - moments H Z y = slope H Z x y (x - y) := by
  funext i
  have h := congrArg Complex.re (secant_apply H Z x y i)
  change (trace (affine H Z x ^ (2*i.val+1+1))).re -
      (trace (affine H Z y ^ (2*i.val+1+1))).re =
    (((secant (affine H Z x) (affine H Z y) Z).map Complex.re) *ᵥ (x-y)) i
  simpa only [Matrix.mulVec,dotProduct,Pi.sub_apply,embed,Complex.re_sum,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    sub_self,mul_zero,sub_zero,Matrix.map_apply] using h.symm

private theorem derivative (H : Mat D) (Z : Fin d → Mat D) (x : Inputs d) :
    HasFDerivAt (moments H Z) (slope H Z x x) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  have h := (continuous_slope H Z x).continuousAt (x:=x)
  have he : ∀ᶠ y in 𝓝 x, ‖slope H Z y x - slope H Z x x‖ < c := by
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp h c hc)
  filter_upwards [he] with y hy
  rw [difference,←_root_.sub_apply]
  apply (ContinuousLinearMap.le_opNorm ..).trans
  exact mul_le_mul_of_nonneg_right hy.le (norm_nonneg _)

private theorem local_inj (H : Mat D) (Z : Fin d → Mat D)
    (hh : ∀ x, (affine H Z x).IsHermitian) (x : Inputs d)
    (hn : (secant (affine H Z x) (affine H Z x) Z).det ≠ 0) :
    ∃ V : Set (Inputs d), IsOpen V ∧ x ∈ V ∧ InjOn (moments H Z) V := by
  let T (p : Inputs d × Inputs d) := (secant (affine H Z p.1) (affine H Z p.2) Z).det
  have ht : Continuous T := (continuous_secant H Z).matrix_det
  have ha : {p | T p ≠ 0} ∈ 𝓝 (x,x) := ht.continuousAt.eventually_ne hn
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp ha
  obtain ⟨W,hw,ho,hx⟩ := mem_nhds_iff.mp (inter_mem hU hV)
  refine ⟨W,ho,hx,?_⟩
  intro y hy z hz he
  by_contra hne
  have hn' : T (y,z) ≠ 0 := h ⟨(hw hy).1,(hw hz).2⟩
  exact hn' (equal_forces_zero (hh y) (hh z) he hne)

private theorem price (A : Mat D) (Z : Fin d → Mat D) :
    ‖(block A Z).det‖ ≤ ‖(secant A A Z).det‖ := by
  rw [secant_self,det_mul,norm_mul,det_diagonal,norm_prod]
  apply le_mul_of_one_le_left (norm_nonneg _)
  apply one_le_prod
  intro i _
  rw [Complex.norm_natCast]
  exact_mod_cast (show 1 ≤ 2*i.val+1+1 by omega)

private theorem jacobian (H : Mat D) (Z : Fin d → Mat D) (x : Inputs d)
    (ha : (affine H Z x).IsHermitian) (hz : ∀ i, (Z i).IsHermitian) :
    ‖(block (affine H Z x) Z).det‖ ≤ |(slope H Z x x).det| := by
  apply (price ..).trans
  let A := secant (affine H Z x) (affine H Z x) Z
  let B := A.map Complex.re
  have he : Complex.ofRealHom.mapMatrix B = A := secant_real ha hz
  change ‖A.det‖ ≤ |LinearMap.det B.toLin'|
  rw [←he,←RingHom.map_det,←LinearMap.det_toMatrix',LinearMap.toMatrix'_toLin']
  exact (Complex.norm_real _).le

/-- The regular part of a fiber cube has small volume even if
singular points of the same fiber occur elsewhere on the slice. -/
theorem regular_volume (H : Mat D) (Z : Fin d → Mat D)
    (hh : ∀ x, (affine H Z x).IsHermitian) (hz : ∀ i, (Z i).IsHermitian)
    {S T : Set (Inputs d)} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hf : MapsTo (moments H Z) S T)
    {L : ℝ} (hl : 0 < L) (hb : ∀ x ∈ S, L ≤ ‖(block (affine H Z x) Z).det‖) :
    ENNReal.ofReal L * volume S ≤ ((d^2+1)^d:ℕ) * volume T := by
  have hn (x) (hx : x ∈ S) : (secant (affine H Z x) (affine H Z x) Z).det ≠ 0 :=
    norm_pos_iff.mp ((hl.trans_le (hb x hx)).trans_le (price ..))
  apply area volume hs ht hf (A:=fun x => slope H Z x x)
    (fun x _ => derivative H Z x) (fun x hx => local_inj H Z hh x (hn x hx))
    (fun x hx => (hb x hx).trans (jacobian H Z x (hh x) hz))
  intro ι _ x hi hx he
  exact multiplicity H Z x hi (fun _ => hh _) (fun i => hn _ (hx i)) he

#print axioms regular_volume

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
