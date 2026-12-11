import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.PositiveBudget.ManyFirstEntries
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.HardWindows
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.FirstVisitSchedule
import Mathlib.Data.Set.Card

/-! # Physical-time intensity of distinct positive-budget entries with hard midpoints -/

open Set Filter MeasureTheory Topology
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.PositiveBudget
open SharpOccupation ReturnExcursions ReturnSpacing.PhysicalComponents
noncomputable section

/-- A retained fraction of records transfers their rate per unit time. -/
private theorem retained_rate {N : ℝ→ℕ} {p : ℝ} (hp : 0<p)
    (hn : Tendsto (fun T : ℝ => (N T:ℝ)/T) atTop (𝓝 p))
    (loss δ : ℝ) (hδ : 0<δ) :
    ∃ η > (0:ℝ), ∀ᶠ T : ℝ in atTop, ∀ m n : ℕ, m+n=N T → (n:ℝ)/N T < loss+η →
      (1-loss)*p-δ < (m:ℝ)/T := by
  let η := δ/(2*(1+p))
  have hη : 0<η := div_pos hδ (by positivity)
  have heq : η*(2*(1+p))=δ := div_mul_cancel₀ _ (by positivity)
  have htarget : (1-loss)*p-δ < (1-loss-η)*p := by nlinarith only [heq,hη,mul_pos hη hp]
  have hlin : Tendsto (fun T : ℝ => (1-loss-η)*((N T:ℝ)/T)) atTop (𝓝 ((1-loss-η)*p)) :=
    tendsto_const_nhds.mul hn
  refine ⟨η,hη,?_⟩
  filter_upwards [hlin.eventually_const_lt htarget,hn.eventually_const_lt hp,eventually_gt_atTop (0:ℝ)] with T hT hN ht
  intro m n hmn hbad
  have hnpos : 0<(N T:ℝ) := (div_pos_iff_of_pos_right ht).mp hN
  have hsum : (m:ℝ)+(n:ℝ)=N T := by exact_mod_cast hmn
  have hgood : (1-loss-η)*(N T:ℝ) < m := by linarith only [hsum,(div_lt_iff₀ hnpos).mp hbad]
  exact hT.trans (by rw [←mul_div_assoc]; exact div_lt_div_of_pos_right hgood ht)

/-- Distinct genuine s-entries with long hard midpoint windows have at
least the displayed rate per unit physical time. Finite subsets certify
the lower count on every sufficiently long observation interval. -/
theorem gaussian_positive_hard_entry_intensity :
    ∃ b > (0:ℝ), ∃ q : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let D := 2^K
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let E := fun j => -H.2.isHermitian.eigenvalues j
      let rate := (physicalArc (1/10))^(D-2)*pairTurnRate E
      let Q := D/64
      let R := (2:ℝ)^(14*Q)/2
      let G := (2:ℝ)^(D^q)
      0<rate ∧ ∀ δ > (0:ℝ), ∀ᶠ T : ℝ in atTop, ∀ z : ℝ, ∀ s : ℕ, (s:ℝ)≤(1+b)*((k+2:ℕ):ℝ) →
        ∃ F : Finset ℝ, (F : Set ℝ) ⊆ hardMidpointEntries H s z R G ∩ Ioc 0 T ∧
          (1-1/(2:ℝ)^(15*Q))*rate-δ < (F.card:ℝ)/T := by
  obtain ⟨b,hb,hu⟩ := gaussian_scalar_outside_at_unit_lag
  obtain ⟨q₁,hgood⟩ := gaussian_scalar_entry_midpoint_windows
  obtain ⟨q₂,hdeadline⟩ := gaussian_full_budget_robust_windows
  refine ⟨b,hb,max q₁ q₂,?_⟩
  filter_upwards [hu,hgood,hdeadline,eventual_unit_separation,gaussian_empty_visit_flux] with ω hu hg hd hs hf
  filter_upwards [hu,hg,hd,(tendsto_add_atTop_nat 1).eventually hs] with k hu hg hd hs
  intro K D H E rate Q R G
  let A := entryDates E (physicalArc (1/10))
  let R₀ := (2:ℝ)^(14*Q)
  let G₁ := (2:ℝ)^(D^q₁)
  let P := nearHilbertContinuousCircuitBudget K
  let loss := 1/(2:ℝ)^(15*Q)
  obtain ⟨hF,hp,hN,_⟩ := hf k (1/10) (by norm_num)
    (by nlinarith only [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg 2])
  have hmem {t T : ℝ} (ht : t∈A T) : 0<t ∧ t≤T ∧ Entry (visitSet H 0 (1/10)) t := (hF t T).mp ht
  have hsep := (hs (1/10) (show (1/10:ℝ)∈Ioc 0 (1/10) from ⟨by norm_num,le_rfl⟩)).2
  have hzero : (0:ℝ)∈visitSet H 0 (1/10) := by
    refine ⟨1,by simp,TwoQubitCircuit.one K,le_rfl,?_⟩
    simp [TwoQubitCircuit.one_eval,unitaryEvolution]
  have hvisit (u : ℝ) : ∃ w∈Icc u (u+G), w∈visitSet H 0 (1/10) := by
    obtain ⟨w,hw,hfit⟩ := hd.1 u
    have hG : (2:ℝ)^(D^q₂)≤G := pow_le_pow_right₀ (by norm_num)
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) (le_max_right ..))
    exact ⟨w,⟨hw.1,hw.2.trans (add_le_add le_rfl hG)⟩,hfit⟩
  refine ⟨hp,?_⟩
  intro δ hδ
  obtain ⟨η,hη,hkeep⟩ := retained_rate (N:=fun T => (A T).card) hp hN loss δ hδ
  filter_upwards [hg η hη,hkeep] with T hgood hkeep
  intro z s hprice
  let good := fun t : ℝ => IsExcursionWindow H P (t/2+z-R₀) (2*R₀) G₁
  let S := (A T).filter good
  have hS {t : ℝ} (ht : t∈S) := hmem (Finset.mem_filter.mp ht).1
  have hband (t : ℝ) (ht : t∈S) : good t := (Finset.mem_filter.mp ht).2
  let v := fun t => PrecisionReturns.firstVisit H (t-1) s (1/10)
  obtain ⟨hinj,hentries⟩ := transfer_scalar_entries H s S (z:=z) (R₀:=R₀) (one_le_pow₀ (by norm_num))
    hvisit (fun _ ht => (hS ht).2.2)
    (fun t ht => (by norm_num : (9:ℝ)/80<3/20).trans (hu s hprice t (hS ht).2.2.1))
    (fun x hx y hy => hsep x (hS hx).2.2.1 y (hS hy).2.2) (fun t ht => (hband t ht).1)
  have hcard : (S.image v).card=S.card := Finset.card_image_of_injOn hinj
  refine ⟨S.image v,?_,?_⟩
  · intro w hw
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hvt,hwindow⟩ := hentries t ht
    have h₁ := hsep 0 hzero t (hS ht).2.2 (hS ht).1
    exact ⟨hwindow,by linarith only [h₁,hvt.1],hvt.2.trans (hS ht).2.1⟩
  · rw [hcard]
    exact hkeep S.card ((A T).filter fun t => ¬good t).card
      (Finset.card_filter_add_card_filter_not (s:=A T) good) (hgood z)

/-- Every true entry inside a bounded interval comes from an outside
origin in the same interval, so the finite physical schedule counts them. -/
theorem finite_hard_midpoint_entries {K : ℕ} (H : selfAdjoint (Register K)) (s : ℕ)
    (z R G a b : ℝ) : (hardMidpointEntries H s z R G ∩ Ioc a b).Finite := by
  apply (PhaseBoundary.FiniteCertificates.finite_firstVisit_schedule H s (by norm_num : (0:ℝ)<1/10) a b).subset
  rintro u ⟨hentry,hu⟩
  obtain ⟨d,hd,hpre⟩ := hentry.1.2
  let t := (max a (u-d)+u)/2
  have hm : max a (u-d)<u := max_lt hu.1 (sub_lt_self u hd)
  have ht : max a (u-d)<t := by dsimp only [t]; linarith only [hm]
  have htu : t<u := by dsimp only [t]; linarith only [hm]
  have hlow := (le_max_right a (u-d)).trans_lt ht
  have hout : 1/10<orbitCircuitDistance H s t := lt_of_not_ge fun h =>
    hpre t ⟨hlow,htu⟩ ((hasProjectiveCircuitApproximation_iff_infDist ..).mpr h)
  have hv := PrecisionReturns.firstVisit_isLeast H t s (by norm_num : (0:ℝ)<1/10)
  refine ⟨s,le_rfl,t,⟨((le_max_left a (u-d)).trans_lt ht).le,htu.le.trans hu.2⟩,hout,
    le_antisymm (hv.2 ⟨htu.le,hentry.1.1⟩) ?_⟩
  by_contra! hearly
  exact hpre _ ⟨hlow.trans_le hv.1.1,hearly⟩ hv.1.2

/-- The literal count of all qualifying positive-budget entries, divided by
elapsed time, has the lower intensity inherited from genuine scalar entries. -/
theorem gaussian_positive_hard_entry_count :
    ∃ b > (0:ℝ), ∃ q : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let D := 2^K
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let E := fun j => -H.2.isHermitian.eigenvalues j
      let rate := (physicalArc (1/10))^(D-2)*pairTurnRate E
      let Q := D/64
      let R := (2:ℝ)^(14*Q)/2
      let G := (2:ℝ)^(D^q)
      0<rate ∧ ∀ δ > (0:ℝ), ∀ᶠ T : ℝ in atTop, ∀ z : ℝ, ∀ s : ℕ, (s:ℝ)≤(1+b)*((k+2:ℕ):ℝ) →
        (1-1/(2:ℝ)^(15*Q))*rate-δ < ((hardMidpointEntries H s z R G ∩ Ioc 0 T).ncard:ℝ)/T := by
  obtain ⟨b,hb,q,h⟩ := gaussian_positive_hard_entry_intensity
  refine ⟨b,hb,q,?_⟩
  filter_upwards [h] with ω h
  filter_upwards [h] with k h
  intro K D H E rate Q R G
  refine ⟨h.1,?_⟩
  intro δ hδ
  filter_upwards [h.2 δ hδ,eventually_gt_atTop (0:ℝ)] with T hT ht
  intro z s hs
  obtain ⟨F,hsub,hF⟩ := hT z s hs
  have hcard := Set.ncard_le_ncard hsub (finite_hard_midpoint_entries H s z R G 0 T)
  rw [Set.ncard_coe_finset] at hcard
  exact hF.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) ht.le)

#print axioms gaussian_positive_hard_entry_count
#print axioms gaussian_positive_hard_entry_intensity
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.PositiveBudget
