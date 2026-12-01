import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.FirstGate.QuantitativeGain.OperatorMargin
import GaloisForLFunctions.HTGeometry.SelfAdjointPropagator

/-! # A finite-angle norm gain controlled by a whole cluster of eigenphases -/

open Matrix Finset
open scoped InnerProductSpace Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
open FirstGate FirstGate.QuantitativeGain
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev Vec (I : Type*) [Fintype I] := EuclideanSpace ℂ I
private abbrev Mat (I : Type*) := Matrix I I ℂ

private def restrictTo (J : Finset I) (v : Vec I) : Vec I :=
  WithLp.toLp 2 (fun j => if j∈J then v j else 0)

private theorem cluster_norm (J : Finset I) (v : Vec I) :
    ‖restrictTo J v‖^2+‖v-restrictTo J v‖^2=‖v‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,←sum_add_distrib]
  exact sum_congr rfl fun j _ => by by_cases hj : j∈J <;> simp [restrictTo,hj]

private theorem cluster_margin (u : I → ℂ) (J : Finset I) (y γ : ℝ) (hy : ∀ j, y≤(u j).re)
    (hg : ∀ j∉J, y+γ≤(u j).re) (v : Vec I) (hv : ‖v‖=1) :
    y+γ*‖v-restrictTo J v‖^2≤(⟪toEuclideanCLM (n:=I) (𝕜:=ℂ) (diagonal u) v,v⟫_ℂ).re := by
  have hj (j : I) : γ*‖(v-restrictTo J v) j‖^2≤((u j).re-y)*‖v j‖^2 := by
    by_cases h : j∈J
    · simpa [restrictTo,h] using mul_nonneg (sub_nonneg.mpr (hy j)) (sq_nonneg ‖v j‖)
    · have he : γ≤(u j).re-y := by linarith only [hg j h]
      simpa [restrictTo,h] using mul_le_mul_of_nonneg_right he (sq_nonneg ‖v j‖)
  have hs := sum_le_sum (s:=univ) fun j _ => hj j
  have hv' : ∑ j, ‖v j‖^2=1 := by rw [←EuclideanSpace.norm_sq_eq,hv,one_pow]
  simp only [←mul_sum,sub_mul,sum_sub_distrib,←EuclideanSpace.norm_sq_eq (v-restrictTo J v)] at hs
  rw [hv',mul_one] at hs
  rw [diagonal_overlap u v]
  linarith only [hs]

/-- A prescribed diagonal compression gives the same overlap slope at every
unit vector supported on the cluster, including superpositions of its levels. -/
private theorem cluster_slope (u : I → ℂ) (J : Finset I) (A : Mat I) (a : I → ℝ) (b : ℝ)
    (hA : ∀ j∈J, ∀ k∈J, A j k=diagonal (fun l => (a l:ℂ)) j k)
    (hb : ∀ j∈J, (u j).im*a j=b) (v : Vec I) :
    let p := restrictTo J v
    (⟪toEuclideanCLM (n:=I) (𝕜:=ℂ) (diagonal u) p,toEuclideanCLM (n:=I) (𝕜:=ℂ) (Complex.I • A) p⟫_ℂ).re=b*‖p‖^2 := by
  intro p
  have hv (j : I) (hj : j∉J) : p j=0 := by simp [p,restrictTo,hj]
  have he (j : I) (hj : j∈J) : (A *ᵥ p.ofLp) j=(a j:ℂ)*p j := by
    rw [←mulVec_diagonal (fun i => (a i:ℂ)) p.ofLp j]
    apply sum_congr rfl
    intro k _
    by_cases hk : k∈J
    · exact congrArg (· * p.ofLp k) (hA j hj k hk)
    · simp only [show p.ofLp k=0 from hv k hk,mul_zero]
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  change (∑ j, ((Complex.I • A)*ᵥ p.ofLp) j*star ((diagonal u*ᵥp.ofLp) j)).re=_
  rw [Complex.re_sum,Matrix.smul_mulVec]
  apply sum_congr rfl
  intro j _
  rw [mulVec_diagonal]
  by_cases hj : j∈J
  · rw [←hb j hj]
    change ((Complex.I*((A*ᵥp.ofLp) j))*star (u j*p j)).re=_
    rw [he j hj]
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.star_def,
      Complex.conj_re,Complex.conj_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  · change (_*star (u j*p j)).re=b*‖p j‖^2
    simp [hv j hj]

/-- The squared error decreases by γb²/64 when the near-extremal cluster
has compression slope b and the other levels have real-part margin γ. -/
theorem cluster_operator_gain (u : I → ℂ) (U : unitary (Mat I)) (hu : diagonal u∈unitary (Mat I))
    (J : Finset I) (A : Mat I) (a : I → ℝ) (ε γ b : ℝ) (hγ : 0≤γ) (hγ' : γ≤2)
    (hb : 0≤b) (hb' : b≤4) (hA : ‖A‖≤2) (hy : ∀ j, 1-ε^2/2≤(u j).re)
    (hg : ∀ j∉J, 1-ε^2/2+γ≤(u j).re)
    (hcomp : ∀ j∈J, ∀ k∈J, A j k=diagonal (fun i => (a i:ℂ)) j k)
    (hs : ∀ j∈J, (u j).im*a j=b) :
    let t := γ*b/64
    ‖U.val-1-(t:ℂ) • (Complex.I • A)‖ ≤ 2*t^2 →
      ‖diagonal u-U.val‖≤Real.sqrt (ε^2-t*b) := by
  intro t hrem
  let Φ := toEuclideanCLM (n:=I) (𝕜:=ℂ)
  have hn : ‖Φ (Complex.I • A)‖≤2 := by
    simpa only [Φ,l2_opNorm_toEuclideanCLM,norm_smul,Complex.norm_I,one_mul] using hA
  have h := quadratic_operator_gain (Φ (diagonal u)) (Φ U.val) (Φ (Complex.I • A)) (restrictTo J)
    ε γ b hγ hγ' hb hb' (norm_apply_of_mem_unitary (Unitary.map_mem Φ hu))
    (norm_apply_of_mem_unitary (Unitary.map_mem Φ U.2)) hn (cluster_norm J)
    (cluster_margin u J _ γ hy hg) (cluster_slope u J A a b hcomp hs)
  have hr : ‖Φ U.val-ContinuousLinearMap.id ℂ _-(t:ℂ) • Φ (Complex.I • A)‖≤2*t^2 := by
    rw [←show Φ 1=ContinuousLinearMap.id ℂ _ from map_one Φ,←map_smul,←map_sub,←map_sub]
    exact (l2_opNorm_toEuclideanCLM _).le.trans hrem
  have hnorm := h hr
  rwa [←map_sub,l2_opNorm_toEuclideanCLM] at hnorm

#print axioms cluster_operator_gain
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
