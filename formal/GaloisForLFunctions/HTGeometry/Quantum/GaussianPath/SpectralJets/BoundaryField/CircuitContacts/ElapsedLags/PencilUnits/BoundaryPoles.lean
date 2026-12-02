import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PhysicalClocks
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.SpectralReadings
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.RealField

/-! # The finitely many candidate pole gaps of the terminal-field pencil -/

open Polynomial Set Filter MeasureTheory Matrix
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
open NestedPrefixes
noncomputable section

/-- Possible pole gaps can be computed from a single polynomial in the
gap, independent of winding, reference energy, and balanced charge. -/
def boundaryPoles (ω : PathPauliDisorder) (k : ℕ) : Finset ℝ :=
  lineCuts (gapCurve (pathHamiltonian (pathPauliDisorderShell ω (k+1)))
    (SpinExtension.lastPauli (k+2) 2)).leadingCoeff

theorem boundaryPoles_card (ω : PathPauliDisorder) (k : ℕ) :
    (boundaryPoles ω k).card≤(2^(k+3))^2 := by
  apply (lineCuts_card _).trans
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using
    gapCurve_leading_degree (pathHamiltonian (pathPauliDisorderShell ω (k+1)))
      (SpinExtension.lastPauli (k+2) 2)

/-- A nonzero exceptional lag for any closing clock has winding angle
divided by lag in the same finite set of pole gaps. -/
theorem gaussian_exceptional_lag_poles :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (k : ℕ) (r i j : Config k) (κ d : ℝ),
      let a y := orderedBoundaryEnergy ω k y i-orderedBoundaryEnergy ω k y j
      d∈exceptionalLags κ a (fieldGaps ω k r) → d≠0 → κ≠0 ∧ κ/d∈boundaryPoles ω k := by
  classical
  filter_upwards [gaussian_finite_anchored_levels] with ω hfin k r i j κ d
  intro a hlag hd
  obtain ⟨m,hsec,hm,center,c,hflat⟩ := mem_iUnion.mp hlag
  obtain ⟨⟨v₁,v₂⟩,hv⟩ := hsec
  have hκ : κ≠0 := by
    intro h
    apply hd
    simpa only [h,zero_mul,zero_div] using hv.symm
  have hij : i≠j := by
    intro h
    subst j
    apply hd
    simpa only [a,sub_self,div_zero,mul_zero,zero_div] using hv.symm
  let l : {l : Config k // l≠j} := ⟨i,hij⟩
  let δ (p : {l : Config k // l≠j}) : ℤ := if p=l then 1 else 0
  have hδ : δ≠0 := fun h => by simpa [δ] using congrFun h l
  have hf (b : ℝ) : {y | a y=b}.Finite := by
    simpa [δ,apply_ite,ite_mul,l,a,fieldGaps] using hfin k j δ hδ b
  let A := pathHamiltonian (pathPauliDisorderShell ω (k+1))
  let Z := SpinExtension.lastPauli (k+2) 2
  let e := Fintype.equivFin (Config k)
  let b (y : ℝ) := (e.trans (Tuple.sort ((boundaryHermitian ω k y).eigenvalues ∘ e.symm))).trans e.symm
  let w := fieldGaps ω k r
  let u (y : ℝ) := ∑ p, (m p:ℝ)*w p y
  obtain ⟨Q,hQ,hread⟩ := monic_gap_action A Z (boundaryHermitian ω k)
    (fun (p : {p : Config k // p≠r}) y => b y p.val) (fun _ y => b y r) (fun p => (m p:ℂ))
  have hindex (y : ℝ) (p : Config k) :
      (boundaryHermitian ω k y).eigenvalues (b y p)=orderedBoundaryEnergy ω k y p := rfl
  have hr (y : ℝ) : Q.eval₂ (evalRingHom (y:ℂ)) (u y:ℂ)=0 := by
    let E := (boundaryHermitian ω k y).eigenvalues
    have hsum : (u y:ℂ)=∑ p, (m p:ℂ)*((E (b y p.val)-E (b y r):ℝ):ℂ) := by
      rw [show u y=∑ p, (m p:ℝ)*w p y from rfl,Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [Complex.ofReal_mul,Complex.ofReal_intCast]
      exact congrArg (fun d : ℝ => (m p:ℂ)*(d:ℂ)) (congrArg₂ (·-·) (hindex y p.val).symm (hindex y r).symm)
    rw [hsum]
    exact hread y
  refine ⟨hκ,mem_lineCuts (leadingCoeff_ne_zero.mpr (gapCurve_ne_zero A Z)) ?_⟩
  exact pole_of_constant_action (gapCurve A Z) Q hQ a u hf (hfin k r m hm)
    (fun y => root_gapCurve A Z y (boundaryHermitian ω k y) (b y i) (b y j))
    hr hκ hd hflat

#print axioms gaussian_exceptional_lag_poles
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
