import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.ClosingTurn
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics.ActionLaw

/-! # Absolute continuity and exceptional ratios of scalar entry dates -/

open Set MeasureTheory Filter Real Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.ContactRatios
open PrecisionReturns EntrySensitivity.PrescribedCharacters EmptyVisitFlux
noncomputable section

/-- Lift of the oriented closing turn at physical error one tenth. -/
def liftedTurn (q : ℤ) : ℝ := (q:ℝ)+SharpOccupation.physicalArc (1/10)

private theorem turn_ne (q : ℤ) : liftedTurn q≠0 := by
  intro h
  apply physicalArc_tenth_irrational
  refine ⟨-(q:ℚ),?_⟩
  push_cast
  dsimp [liftedTurn] at h
  linarith only [h]

/-- Two different windings of the same oriented pair have transcendental
date ratio, since the common fractional turn is transcendental. -/
private theorem eq_one_of_winding_quotient_algebraic (q m : ℤ)
    (h : IsAlgebraic ℚ (liftedTurn q / liftedTurn m)) : liftedTurn q / liftedTurn m=1 := by
  let a := liftedTurn q / liftedTurn m
  have he : a*liftedTurn m=liftedTurn q := div_mul_cancel₀ _ (turn_ne m)
  by_contra hn
  have han : a-1≠0 := sub_ne_zero.mpr hn
  have hv : SharpOccupation.physicalArc (1/10)=((q:ℝ)-a*(m:ℝ))/(a-1) := by
    apply (eq_div_iff han).mpr
    dsimp only [liftedTurn] at he
    linear_combination he
  let F := algebraicClosure ℚ ℝ
  have ha : a∈F := mem_algebraicClosure_iff.mpr h
  apply tenth_closing_turn_transcendental
  rw [hv]
  exact mem_algebraicClosure_iff.mp (F.div_mem (F.sub_mem (F.intCast_mem q)
    (F.mul_mem ha (F.intCast_mem m))) (F.sub_mem ha F.one_mem))

/-- Every physical entry selects an oriented gap. The order of the
endpoints distinguishes this pair from its reversal. -/
private theorem entry_gap {K : ℕ} (H : selfAdjoint (Register K)) {b : ℝ}
    (hb : 1/10<orbitCircuitDistance H 0 b) :
    let E := H.2.isHermitian.eigenvalues
    let v := firstVisit H b 0 (1/10)
    ∃ i j, E i<E j ∧ ∃ q : ℤ, v*(E i-E j)=2*π*liftedTurn q := by
  have he : (0:ℝ)<1/10 := by norm_num
  have hs : (1/10:ℝ)<sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  intro E v
  let w := fun l => -E l/(2*π)
  have hr := (SharpOccupation.physicalArc_spec he hs).1
  obtain ⟨i,j,hface⟩ := (entry_iff_closed_face w hr.1.le hr.2).mp
    (FirstGate.first_empty_entry_of_outside H he hs hb).2
  have hw : -E j/(2*π)< -E i/(2*π) := hface.1
  have hij := neg_lt_neg_iff.mp ((div_lt_div_iff_of_pos_right Real.two_pi_pos).mp hw)
  obtain ⟨q,hq⟩ := FirstGate.lift_gap (fun l => -E l) v i j hface.2.1
  have hh := (div_eq_iff Real.two_pi_pos.ne').mp hq
  rw [neg_sub_neg] at hh
  exact ⟨i,j,hij,q,hh.trans (mul_comm _ _)⟩

private theorem gap_quotient_null (S : Set ℝ) (hS : volume S=0) (k : ℕ)
    (i j p b : Fin (2^(k+3))) (q m : ℤ) :
    ∀ᵐ ω ∂pathPauliDisorderLaw,
      let u := pathPauliDisorderShell ω (k+1)
      let x := fun l => u (pathCoeffEquiv (k+1) l)
      let E := sortedEnsembleSpectrum (chainPauliFin_isHermitian (k+3)) x
      E i<E j → E p<E b → (i≠p ∨ j≠b) →
        (liftedTurn q / liftedTurn m)*((E p-E b)/(E i-E j))∉S := by
  classical
  let a := liftedTurn q/liftedTurn m
  have ha : a≠0 := div_ne_zero (turn_ne _) (turn_ne _)
  let w (l : Fin (2^(k+3))) := (if l=p then a else 0)-(if l=b then a else 0)
  have hb : ∑ l, w l=0 := by simp [w,sum_sub_distrib]
  by_cases ho : ∃ l, l≠i ∧ l≠j ∧ w l≠0
  · by_cases hij : i=j
    · subst j; exact .of_forall fun _ h => (lt_irrefl _ h).elim
    have hg := SingleHarmonics.physical_normalized_action_null k i j hij w hb ho S hS
    have hc : centredProductGaussian (Fin (Fintype.card (ChainLabel (k+3)))) 1 ≪ volume :=
      productGaussian_absolutelyContinuous _ one_ne_zero _
    filter_upwards [(gaussian_pauli_prefix_coordinates_law (k+1)).quasiMeasurePreserving.ae
      (hc.ae_le hg)] with ω hω
    intro u x E _ _ _
    have hw : normalizedAction w E i j=a*((E p-E b)/(E i-E j)) := by
      unfold normalizedAction
      simp [w,sub_mul,ite_mul,sum_sub_distrib]
      ring
    exact fun h => hω (hw.symm ▸ h)
  · exact .of_forall fun ω => by
      intro u x E hij hpb hdiff
      have hpb' : p≠b := fun h => hpb.ne (congrArg E h)
      have ends (l : Fin (2^(k+3))) (hl : w l≠0) : l=i ∨ l=j := by
        by_contra! h
        exact ho ⟨l,h.1,h.2,hl⟩
      have hp := ends p (by simpa [w,hpb'] using ha)
      have hh := ends b (by simpa [w,hpb'.symm] using ha)
      rcases hp with rfl|rfl <;> rcases hh with rfl|rfl
      · exact (hpb' rfl).elim
      · exact (hdiff.elim (fun h => h rfl) (fun h => h rfl)).elim
      · exact (hij.asymm hpb).elim
      · exact (hpb' rfl).elim

/-- Outside the explicit winding quotients, ratios of two selected entry
dates miss every prescribed Lebesgue-null set. Distinct entries have
transcendental date ratio. Both origins can depend on the entire chain. -/
theorem gaussian_scalar_entry_ratios (S : Set ℝ) (hS : volume S=0) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
        isSelfAdjoint_pathHamiltonian _⟩
      let E := H.2.isHermitian.eigenvalues
      ∀ b>0, 1/10<orbitCircuitDistance H 0 b → ∀ c>0, 1/10<orbitCircuitDistance H 0 c →
        let t := firstVisit H b 0 (1/10)
        let v := firstVisit H c 0 (1/10)
        (t/v∈S → ∃ i j, E i<E j ∧ ∃ q m : ℤ, t*(E i-E j)=2*π*liftedTurn q ∧
          v*(E i-E j)=2*π*liftedTurn m ∧ t/v=liftedTurn q/liftedTurn m) ∧
          (t≠v → Transcendental ℚ (t/v)) := by
  let A := S ∪ {a : ℝ | IsAlgebraic ℚ a}
  have hA : volume A=0 := measure_union_null hS ((Algebraic.countable ℚ ℝ).measure_zero volume)
  have allPairs (k : ℕ) := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    ae_all_iff.mpr fun p => ae_all_iff.mpr fun b => ae_all_iff.mpr fun q =>
      ae_all_iff.mpr fun m => gap_quotient_null A hA k i j p b q m
  filter_upwards [ae_all_iff.mpr allPairs,gaussian_path_all_prefixes_maximally_projective] with ω hω hmax k
  intro K H E b _ hb c hc hc' t v
  have he : (0:ℝ)<1/10 := by norm_num
  have hv : 0<v := hc.trans_le (firstVisit_isLeast H c 0 he).1.1
  obtain ⟨i,j,hij,q,hq⟩ := entry_gap H hb
  obtain ⟨p,d,hpd,m,hm⟩ := entry_gap H hc'
  obtain ⟨e,he'⟩ := physical_sorted_order k ω (hmax k).injective
  let x := fun l => pathPauliDisorderShell ω (k+1) (pathCoeffEquiv (k+1) l)
  let F := sortedEnsembleSpectrum (chainPauliFin_isHermitian K) x
  change ∀ l, E l=F (e l) at he'
  change t*(E i-E j)=2*π*liftedTurn q at hq
  change v*(E p-E d)=2*π*liftedTurn m at hm
  have g : E i-E j≠0 := sub_ne_zero.mpr hij.ne
  have ratio : t/v=liftedTurn q/liftedTurn m*((E p-E d)/(E i-E j)) := by
    field_simp [hv.ne',turn_ne m,g]
    linear_combination (liftedTurn m)*hq-(liftedTurn q)*hm
  have same (ha : t/v∈A) : i=p ∧ j=d := by
    by_contra h
    have hdiff : e i≠e p ∨ e j≠e d := by
      by_contra! eq
      exact h ⟨e.injective eq.1,e.injective eq.2⟩
    have law := hω k (e i) (e j) (e p) (e d) q m
    change F (e i)<F (e j) → F (e p)<F (e d) → _ →
      (liftedTurn q/liftedTurn m)*((F (e p)-F (e d))/(F (e i)-F (e j)))∉A at law
    simp only [←he'] at law
    exact law hij hpd hdiff (ratio ▸ ha)
  have winding (ha : t/v∈A) : t/v=liftedTurn q/liftedTurn m := by
    obtain ⟨rfl,rfl⟩ := same ha
    simpa only [div_self g,mul_one] using ratio
  constructor
  · intro h
    obtain ⟨hip,hjd⟩ := same (Or.inl h)
    exact ⟨i,j,hij,q,m,hq,by simpa only [hip,hjd] using hm,winding (Or.inl h)⟩
  intro htv halg
  have hh := winding (Or.inr halg)
  have h1 := eq_one_of_winding_quotient_algebraic q m (hh ▸ halg)
  exact htv ((div_eq_one_iff_eq hv.ne').mp (hh.trans h1))

#print axioms gaussian_scalar_entry_ratios

/-- Absolute dates of distinct scalar entries on the same prefix have
transcendental ratio, simultaneously over both outside origins. -/
theorem gaussian_distinct_scalar_dates :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
        isSelfAdjoint_pathHamiltonian _⟩
      ∀ b>0, 1/10<orbitCircuitDistance H 0 b → ∀ c>0, 1/10<orbitCircuitDistance H 0 c →
        let t := firstVisit H b 0 (1/10)
        let v := firstVisit H c 0 (1/10)
        t≠v → Transcendental ℚ (t/v) := by
  filter_upwards [gaussian_scalar_entry_ratios ∅ (measure_empty)] with ω hω k
  intro K H b hb hf c hc hg
  exact (hω k b hb hf c hc hg).2

#print axioms gaussian_distinct_scalar_dates
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.ContactRatios
