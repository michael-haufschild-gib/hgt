import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.Sublevel
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.PolynomialWindow.DateTail

/-! # Simultaneous finite-prefix sublevel estimate for all longitudinal fields -/

open MeasureTheory ProbabilityTheory Set Filter Finset
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest
open ClockAdjustment
open private bond_product from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.FreeAxis.PathConjugation
open private continuous_fieldTest from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.Sublevel
noncomputable section
local instance : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance

private theorem edges {n : ℕ} (e : Fin (n+1)) {r : ℝ} (hr : 0<r) :
    let B (q : PathLabel n) := (fieldLaw n).real {h | |fieldTest h q| < 2*(2:ℝ)^(n+2)*r^4}
    B (leftSite e 2) ≤ 8*r ∧ B (rightSite e 2) ≤ 8*r := by
  intro B
  let p := leftSite e 2
  let q := rightSite e 2
  let l := ClockAdjustment.edgeLabel e 2 2
  let P (i : PathLabel n) := finitePauliMatrix (pathWord i)
  have hqp : q≠p := fun he => e.castSucc_lt_succ.ne (congrArg Prod.fst (Sum.inl.inj he)).symm
  have hpq : P p*P q=P l := (bond_product e 2 2).symm
  have hstar (i : PathLabel n) : star (P i)=P i := (finitePauliMatrix_isHermitian _).eq
  have hrev : P q*P p=P l := by simpa only [star_mul,hstar] using congrArg star hpq
  exact ⟨gaussian_cubic_test q p l hqp.symm Sum.inr_ne_inl hrev (hpq.trans hrev.symm) hr,
    gaussian_cubic_test p q l hqp Sum.inr_ne_inl hpq (hrev.trans hpq.symm) hr⟩

private theorem site_tail {n : ℕ} (v : Fin (n+2)) {r : ℝ} (hr : 0<r) :
    (fieldLaw n).real {h | |fieldTest h (.inl (v,2))| < 2*(2:ℝ)^(n+2)*r^4} ≤ 8*r :=
  Fin.cases (motive:=fun i => (fieldLaw n).real {h | |fieldTest h (.inl (i,2))| <
    2*(2:ℝ)^(n+2)*r^4} ≤ 8*r) (edges (n:=n) 0 hr).1 (fun e => (edges e hr).2) v

/-- A single finite-prefix exception of probability at most 8Kr
covers every site, including the two endpoints of the open chain. -/
theorem all_site_tail (n : ℕ) {r : ℝ} (hr : 0<r) :
    pathPauliDisorderLaw.real {ω | ∃ v : Fin (n+2),
      |fieldTest (fun i => pathPauliDisorderShell ω n i) (.inl (v,2))| < 2*(2:ℝ)^(n+2)*r^4}
      ≤ 8*(n+2:ℕ)*r := by
  let X (ω) : Coeff n := fun i => pathPauliDisorderShell ω n i
  let A (v : Fin (n+2)) := {h : Coeff n | |fieldTest h (.inl (v,2))| < 2*(2:ℝ)^(n+2)*r^4}
  have hm (v) : MeasurableSet (A v) := measurableSet_lt
    (continuous_fieldTest (.inl (v,2))).abs.measurable measurable_const
  change pathPauliDisorderLaw.real {ω | ∃ v, X ω∈A v}≤_
  rw [show {ω | ∃ v, X ω∈A v}=⋃ v, X ⁻¹' A v by ext; simp]
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑ _v : Fin (n+2), 8*r := sum_le_sum fun v _ => by
      rw [(BlockDilations.prefix_measure n).measureReal_preimage (hm v).nullMeasurableSet]
      exact site_tail v hr
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

#print axioms all_site_tail
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest
