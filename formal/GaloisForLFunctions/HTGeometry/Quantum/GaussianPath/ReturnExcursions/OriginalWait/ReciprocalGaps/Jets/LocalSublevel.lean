import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets.GaussianRank
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Detuning.SortedResponse
import GaloisForLFunctions.HTGeometry.TwoLocalPauliSpectralJetLaw
import GaloisForLFunctions.HTGeometry.KleinbockMargulis.Nondegenerate
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-! # Local sublevel estimates for every anchored reciprocal energy form -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
noncomputable section
open SpectralJets Matrix KleinbockMargulis Metric MeasureTheory Filter Topology
open private numbered_simple from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PauliDetector
open private packet_sorted_permutation from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Detuning.SortedResponse
open private zeroBits support_injective from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets.OnsiteJacobian
open scoped Classical Matrix.Norms.Elementwise

private theorem physicalWords_pos (k : ℕ) {i} (hi : i ≠ pivotRow k) :
    0 < (physicalWords k i).length := by
  by_contra! h
  have he : support (zeroBits (k+2)) ((qubitConfigFin (k+2)).symm i) = ∅ := by
    apply Finset.card_eq_zero.mp
    simpa only [physicalWords,List.length_map,siteWord,Finset.length_toList,Nat.le_zero] using h
  have hz : (qubitConfigFin (k+2)).symm i=zeroBits (k+2) :=
    support_injective (zeroBits (k+2)) (he.trans (by simp [support]))
  exact hi ((qubitConfigFin (k+2)).symm_apply_eq.mp hz)

private theorem realMixed_eq {p : ℕ} (v : List (Fin p)) (g : (Fin p → ℝ) → ℝ) :
    realMixed v g = orderedStarCouplingDeriv v g := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    funext x
    have hline (t : ℝ) : realLine x i t = Function.update x i (x i+t) := by
      funext j
      by_cases h : j=i <;> simp [realLine,Function.update_apply,h]
    simp only [realMixed,orderedStarCouplingDeriv,ih,hline]
    simpa only [add_zero] using deriv_comp_const_add
      (fun s => orderedStarCouplingDeriv v g (Function.update x i s)) (x i) 0

/-- Each column omits a single fixed sorted eigenline. -/
def partners {D : ℕ} (a : Fin D) := (Fintype.equivFin {j : Fin D // j≠a}).symm

def sortedReciprocals {p D : ℕ} {P : Fin p → Matrix (Fin D) (Fin D) ℂ}
    (hP : ∀ i, (P i).IsHermitian) (a : Fin D) (y : Fin p → ℝ)
    (j : Fin (Fintype.card {i : Fin D // i≠a})) : ℝ :=
  (sortedEnsembleSpectrum hP y a-sortedEnsembleSpectrum hP y (partners a j).val)⁻¹

/-- A nonsingular reciprocal table detects every affine combination by a positive-order
real directional derivative. The common ball and constant range over all weights. -/
private theorem local_good {p D K : ℕ} [NeZero p] (hK : 0 < K)
    {P : Fin p → Matrix (Fin D) (Fin D) ℂ} (hP : ∀ i, (P i).IsHermitian)
    (θ : Fin p → ℝ) (hθ : Function.Injective (isHermitian_spectralEnsembleMatrix hP θ).eigenvalues)
    (F : Fin D → (Fin p → ℂ) → ℂ) (hF : ∀ j, AnalyticAt ℂ (F j) (realEmbed θ) ∧
      ∀ᶠ z in 𝓝 (realEmbed θ), matrixCharpolyRelation (∑ i, z i • P i,F j z)=0)
    (hs : Function.Injective (fun j => F j (realEmbed θ)))
    (k : Fin D) (v : Fin D → List (Fin p)) (hv : ∀ i, i≠k → 0 < (v i).length ∧ (v i).length ≤ K)
    (hdet : ∀ b, (table k b v F (realEmbed θ)).det≠0) (a : Fin D) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ c w, IsGood C (((p:ℝ)*K)⁻¹)
      (fun y => c+comb w (sortedReciprocals hP a) y) (ball θ r) := by
  obtain ⟨hsi,e,he⟩ := packet_sorted_permutation hP θ F hF hs
  let b := e.symm a
  let A := table k b v F (realEmbed θ)
  let g := sortedReciprocals hP a
  have ha (j) : AnalyticAt ℝ (fun y => g y j) θ :=
    ((analyticAt_sortedEnsembleSpectrum hP hθ a).sub
      (analyticAt_sortedEnsembleSpectrum hP hθ (partners a j).val)).inv
        (sub_ne_zero.mpr (hsi.ne (partners a j).property.symm))
  have hsm : ContDiffAt ℝ (K:ℕ) g θ := contDiffAt_pi.mpr fun j => (ha j).contDiffAt
  obtain ⟨U,hU,hop,hmem⟩ := _root_.mem_nhds_iff.mp (hsm.eventually (by simp))
  apply prop_3_4 hK hop (fun y hy => hU hy) hmem
  intro w hw
  let ι (j) : {i : Fin D // i≠b} := ⟨e.symm (partners a j).val,
    fun hh => (partners a j).property (e.symm.injective hh)⟩
  have hι : Function.Injective ι := fun i j hij => (partners a).injective
    (Subtype.ext (e.symm.injective (congrArg Subtype.val hij)))
  let cols (j) := A.col (ι j).val-A.col b
  have hli : LinearIndependent ℂ cols :=
    ((affineIndependent_iff_linearIndependent_vsub ℂ A.col b).mp
      (Matrix.linearIndependent_cols_of_det_ne_zero (hdet b)).affineIndependent).comp ι hι
  have hz : ∑ j, (w j:ℂ) • cols j=0 := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,cols,Pi.sub_apply,Matrix.col_apply]
    by_cases hik : i=k
    · simp [A,table,hik]
    · have horder := hv i hik
      let m := fun l => Pi.single ((v i).get l) (1:ℝ)
      have hder (j) : A i (ι j).val = ((iteratedFDeriv ℝ (v i).length g θ m) j:ℂ) := by
        let u := (ι j).val
        have hne := sub_ne_zero.mpr (hs.ne (ι j).property.symm)
        have hfun : (fun y => (F b (realEmbed y)-F u (realEmbed y))⁻¹) =ᶠ[𝓝 θ] fun y => (g y j:ℂ) := by
          filter_upwards [he b,he u] with y hby huy
          rw [hby,huy]
          simp only [g,sortedReciprocals,b,u,ι,Equiv.apply_symm_apply,Complex.ofReal_inv,Complex.ofReal_sub]
        have hr := mixed_of_real_germ (((hF b).1.sub (hF u).1).inv hne) hfun (v i)
        rw [realMixed_eq,orderedStarCouplingDeriv_eq_iteratedFDeriv _ _ _ (ha j).contDiffAt] at hr
        change (if i=k then _ else if (ι j).val=b then _ else _) = _
        rw [if_neg hik,if_neg (ι j).property,hr]
        change (iteratedFDeriv ℝ (v i).length ((ContinuousLinearMap.proj j) ∘ g) θ m:ℂ)=_
        rw [ContinuousLinearMap.iteratedFDeriv_comp_left (ContinuousLinearMap.proj j)
          (hsm.of_le (by exact_mod_cast horder.2)) le_rfl]
        rfl
      have hpiv : A i b=0 := by simp [A,table,hik]
      simp only [hpiv,sub_zero,hder,←Complex.ofReal_mul,←Complex.ofReal_sum]
      exact_mod_cast hw _ horder.1 horder.2 m
  funext j
  exact_mod_cast Fintype.linearIndependent_iff.mp hli _ hz j

/-- On almost every Gaussian path, every prefix has one local sublevel estimate for all
affine weights on every anchored reciprocal row of its sorted physical spectrum. -/
theorem gaussian_anchored_reciprocal_local_good :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let K := k+3
      let p := Fintype.card (ChainLabel K)
      let θ := fun i => pathPauliDisorderShell ω (k+1) (pathCoeffEquiv (k+1) i)
      ∀ a, ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ c w, IsGood C (((p:ℝ)*K)⁻¹)
        (fun y => c+comb w (sortedReciprocals (chainPauliFin_isHermitian K) a) y) (ball θ r) := by
  filter_upwards [gaussian_reciprocal_site_jets,numbered_simple] with ω hω hθ k
  intro K p θ a
  obtain ⟨F,hF,hv,hd⟩ := hω k
  have hi : Function.Injective (fun j => F j (realEmbed θ)) := by
    intro i j hij
    rw [(hF i).2.1,(hF j).2.1] at hij
    exact hθ k (Complex.ofReal_injective hij)
  haveI : Nonempty (ChainLabel K) := ⟨(pathLabelEquiv (k+1)) (.inl (0,2))⟩
  haveI : NeZero p := ⟨Fintype.card_ne_zero⟩
  exact local_good (by omega : 0 < K) (chainPauliFin_isHermitian K) θ (hθ k)
    F (fun i => ⟨(hF i).1,(hF i).2.2⟩) hi _ _ (fun i h => ⟨physicalWords_pos _ h,hv i⟩) hd a

#print axioms gaussian_anchored_reciprocal_local_good
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
