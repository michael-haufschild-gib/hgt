import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.Physical
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.FieldResponse

/-! # Field derivative at the recomputed first scalar visit

The active energy pair determines all directions of the absolute
date. Subtracting the derivative of the crossing gives the elapsed
response even when that crossing moves. -/

namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates
noncomputable section
open Set Matrix MeasureTheory Filter Topology Metric
open scoped Matrix.Norms.L2Operator
open PrescribedTimes PrecisionReturns PhaseBoundary.FiniteCertificates
variable {n : ℕ}
open private numberedGenerator_smul from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.WindowEvent

theorem field_eq (x y : X n) (z : ℝ) :
    prefixGenerator n (x+z • y) = fieldLine (prefixGenerator n x) (prefixGenerator n y) z := by
  apply Subtype.ext
  change numberedGenerator n (x+z • y) = numberedGenerator n x + (z:ℂ) • numberedGenerator n y
  have ha (v : X n) : numberedGenerator n (x+v)=numberedGenerator n x+numberedGenerator n v := by
    simp only [numberedGenerator,Pi.add_apply,Complex.ofReal_add,add_smul,Finset.sum_add_distrib]
  rw [ha,numberedGenerator_smul]

private theorem along (x y : X n) :
    HasDerivAt (fun z : ℝ => x+z • y) y 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x

private theorem response {x : X n}
    (h : ∀ᶠ p in 𝓝 (x,initial n x), visit n 0 (1/10) p.1 p.2=absolute n 0 p.1)
    (y : X n) {a : ℝ}
    (hd : HasDerivAt (fun z => firstVisit (fieldLine (prefixGenerator n x)
        (prefixGenerator n y) z) (initial n x) 0 (1/10)) a 0) :
    HasDerivAt (fun z : ℝ => absolute n 0 (x+z • y)) a 0 := by
  have ht : Tendsto (fun z : ℝ => (x+z • y,initial n x)) (𝓝 0) (𝓝 (x,initial n x)) := by
    simpa only [zero_smul,add_zero] using ((along x y).continuousAt.prodMk
      (continuousAt_const (y:=initial n x))).tendsto
  apply hd.congr_of_eventuallyEq
  filter_upwards [ht.eventually h] with z hz
  rw [←field_eq]
  exact hz.symm

/-- A single pair determines the derivative in every microscopic
coupling with the origin recomputed on each neighboring field. -/
theorem gaussian_recomputed :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let n := k+1
      let P := nearHilbertContinuousCircuitBudget (n+2)
      let x := fun i => pathPauliDisorderShell ω n (pathCoeffEquiv n i)
      let H := prefixGenerator n x
      let E := H.2.isHermitian.eigenvalues
      let V : Register (n+2) := H.2.isHermitian.eigenvectorUnitary
      let v := absolute n 0 x
      ∃ i j, E i ≠ E j ∧ ∀ y : X n,
        let d := fun l => ((star V*numberedGenerator n y*V) l l).re
        let a := -v*(d i-d j)/(E i-E j)
        fderiv ℝ (absolute n 0) x y = a ∧
        fderiv ℝ (crossingWait n P 0) x y = a - fderiv ℝ (initial n) x y := by
  have hs : (1/10:ℝ) < Real.sqrt 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  filter_upwards [gaussian_stable_dates,gaussian_first_empty_field_response (1/10)
    (by norm_num) hs] with ω hr h
  filter_upwards [hr] with k hk n P x H E V v
  obtain ⟨hp,hi,hv⟩ := hk
  obtain ⟨hw,ha,hg,hfix⟩ := hv 0 (Nat.zero_le _)
  have hd : 1/10 < orbitCircuitDistance H 0 (initial n x) := by
    by_contra! he
    have hf := (hasProjectiveCircuitApproximation_iff_infDist _ 0 (1/10:ℝ)).mpr he
    exact (sub_pos.mp hw).not_ge ((firstVisit_isLeast H (initial n x) 0
      (by norm_num : (0:ℝ) < 1/10)).2 ⟨le_rfl,hf⟩)
  have he : (⟨pathHamiltonian (pathPauliDisorderShell ω n),
      isSelfAdjoint_pathHamiltonian _⟩ : selfAdjoint (Register (n+2))) = H :=
    Subtype.ext (numberedGenerator_shell _).symm
  let pair (G : selfAdjoint (Register (n+2))) :=
    let F := G.2.isHermitian.eigenvalues
    let W : Register (n+2) := G.2.isHermitian.eigenvectorUnitary
    let u := firstVisit G (initial n x) 0 (1/10)
    1/10 < orbitCircuitDistance G 0 (initial n x) →
    ∃ i j, F i ≠ F j ∧ ∀ Z : selfAdjoint (Register (n+2)),
      let d := fun l => ((star W*Z.val*W) l l).re
      HasDerivAt (fun z => firstVisit (fieldLine G Z z) (initial n x) 0 (1/10))
        (-u*(d i-d j)/(F i-F j)) 0
  have h' : pair H := (congrArg pair he).mp (h k (initial n x) hp)
  obtain ⟨i,j,hij,hh⟩ := h' hd
  refine ⟨i,j,hij,?_⟩
  intro y d a
  have hd' : HasDerivAt (fun z : ℝ => absolute n 0 (x+z • y)) a 0 :=
    response hfix y (hh (prefixGenerator n y))
  have heq : x=x+(0:ℝ) • y := by rw [zero_smul,add_zero]
  exact ⟨(ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (along x y) heq).unique hd',
    (hg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (along x y) heq).unique
      (hd'.sub (hi.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (along x y) heq))⟩
end

#print axioms gaussian_recomputed
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates
