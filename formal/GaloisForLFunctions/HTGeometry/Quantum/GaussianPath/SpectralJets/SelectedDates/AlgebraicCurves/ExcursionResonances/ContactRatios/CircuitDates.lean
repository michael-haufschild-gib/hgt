import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.AlgebraicLags.PrescribedConstants
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ClosingRatio
import GaloisForLFunctions.RHTower.GelfondSchneider

/-! # Multipliers relating the original circuit contacts to scalar entries -/

open Set MeasureTheory Filter Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.ContactRatios
open PrecisionReturns EntrySensitivity.PrescribedCharacters
noncomputable section

/-- Closing-pair phase at a multiple of a scalar entry of winding q. -/
def windingPhase (q : ℤ) (a : ℝ) : ℂ :=
  Complex.exp ((-Complex.I * ((2*π*((q:ℝ)+SharpOccupation.physicalArc (1/10)):ℝ):ℂ)) * (a:ℂ))

/-- Divide the logarithm by an integer to enter the principal strip. Both
exponential values on this shorter branch are roots of the original ones. -/
private theorem algebraic_multiplier {z : ℂ} {a : ℝ}
    (hz : IsAlgebraic ℚ (Complex.exp z)) (hne : Complex.exp z ≠ 1)
    (ha : IsAlgebraic ℚ a) (hp : IsAlgebraic ℚ (Complex.exp (z*(a:ℂ)))) : ¬ Irrational a := by
  intro hi
  obtain ⟨n,hn⟩ := exists_nat_gt |z.im|
  have hnR : 0 < (n:ℝ) := (abs_nonneg _).trans_lt hn
  have hnN : 0 < n := by exact_mod_cast hnR
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hnN.ne'
  let w := z/(n:ℂ)
  have hzw : (n:ℂ)*w=z := by dsimp only [w]; field_simp
  have hw : |w.im|<1 := by
    change |(z/((n:ℝ):ℂ)).im|<1
    rw [Complex.div_ofReal_im,abs_div,abs_of_pos hnR,div_lt_one hnR]
    exact hn
  have hlog : Complex.log (Complex.exp w)=w :=
    Complex.log_exp (by linarith only [(abs_lt.mp hw).1,Real.pi_gt_three])
      (by linarith only [(abs_lt.mp hw).2,Real.pi_gt_three])
  have hpow : Complex.exp w ^ n=Complex.exp z := by rw [←Complex.exp_nat_mul,hzw]
  have hb : IsAlgebraic ℚ (Complex.exp w) := .of_pow hnN (hpow.symm ▸ hz)
  have hb1 : Complex.exp w≠1 := fun h => hne (by rw [←hpow,h,one_pow])
  have haC : IsAlgebraic ℚ (a:ℂ) := by
    simpa [Complex.coe_algebraMap] using ha.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  have hirr : ¬ ∃ r : ℚ, (a:ℂ)=(r:ℂ) := by
    rintro ⟨r,hr⟩
    exact hi ⟨r,by simpa using (congrArg Complex.re hr).symm⟩
  have ht := GaloisForLFunctions.RHTower.gelfondSchneider_holds _ _
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr hb) (Complex.exp_ne_zero _) hb1
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr haC) hirr
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),hlog] at ht
  apply ht (.of_pow hnN ?_)
  rwa [←Complex.exp_nat_mul,←mul_assoc,hzw]

private theorem winding_one (q : ℤ) : windingPhase q 1=closingRatio (1/10) := by
  let E (b : Bool) : ℝ := if b then 1 else 0
  let t := 2*π*((q:ℝ)+SharpOccupation.physicalArc (1/10))
  have h := anchor_div_at_closing_gap E (i:=true) (j:=false) (t:=t) (ε:=1/10) (q:=q)
    (by simp [E,t])
  simpa [E,t,anchorPhase,windingPhase] using h

/-- For every winding, an algebraic multiplier with algebraic observed
phase has to be rational. This holds on all logarithm branches. -/
theorem rational_winding_multiplier (q : ℤ) (a : ℝ) (ha : IsAlgebraic ℚ a)
    (hp : IsAlgebraic ℚ (windingPhase q a)) : ¬ Irrational a := by
  have he : (0:ℝ)<1/10 := by norm_num
  have hs : (1/10:ℝ)<sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hb := (closingRatio_algebraic_iff he hs).mpr
    (show IsAlgebraic ℚ (((1/10:ℝ):ℂ)) by simpa using (isAlgebraic_algebraMap (A:=ℂ) (1/10:ℚ)))
  have hn : closingRatio (1/10)≠1 := by
    intro h
    have hh := closingRatio_add_inv he hs
    rw [h] at hh
    norm_num at hh
  let z := -Complex.I * ((2*π*((q:ℝ)+SharpOccupation.physicalArc (1/10)):ℝ):ℂ)
  have hz : Complex.exp z=closingRatio (1/10) := by simpa [z,windingPhase] using winding_one q
  exact algebraic_multiplier (hz.symm ▸ hb) (hz.trans_ne hn) ha hp

private theorem relative_phase {I : Type} (E : I → ℝ) (i j : I) {v : ℝ} (hv : v≠0)
    {q : ℤ} (hq : v*(E i-E j)=2*π*((q:ℝ)+SharpOccupation.physicalArc (1/10))) (t : ℝ) :
    anchorPhase E i t / anchorPhase E j t=windingPhase q (t/v) := by
  rw [anchorPhase,anchorPhase,←Complex.exp_sub,windingPhase,←hq]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hv]
  ring

/-- Fix any countable list of multipliers. On one typical chain, at every
scalar entry from a positive outside origin, a single winding restricts
all original circuit contact dates. Every listed ratio must yield an
algebraic closing-pair phase. All algebraic ratios are rational. -/
theorem gaussian_contact_date_multipliers (S : Set ℝ) (hS : S.Countable) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
        isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget K
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        ∀ b>0, 1/10<orbitCircuitDistance H 0 b → let v := firstVisit H b 0 (1/10)
          ∃ q : ℤ, ∀ t : ℝ, (t=σ ∨ ∃ s≤P, t=firstVisit H σ s (1/10)) →
            (t/v∈S → IsAlgebraic ℚ (windingPhase q (t/v))) ∧
            (IsAlgebraic ℚ (t/v) → ¬ Irrational (t/v)) := by
  let A := S ∪ {a : ℝ | IsAlgebraic ℚ a}
  letI : Countable A := (hS.union (Algebraic.countable ℚ ℝ)).to_subtype
  let C := range (fun p : ℤ × A => windingPhase p.1 p.2)
  have he : (0:ℝ)<1/10 := by norm_num
  have hs : (1/10:ℝ)<sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  filter_upwards [gaussian_contact_constants C (countable_range _),
    gaussian_first_entry_character ∅ countable_empty (1/10) he hs] with ω hω hentry
  filter_upwards [hω] with k hk
  intro K H P
  obtain ⟨σ,hσ,hcross,hpre,hconst⟩ := hk
  refine ⟨σ,hσ,hcross,hpre,?_⟩
  intro b hb hout v
  have hv := hb.trans (FirstGate.first_empty_entry_of_outside H he hs hout).1
  obtain ⟨i,j,_,⟨q,hq⟩,_⟩ := hentry k b hb hout
  refine ⟨q,?_⟩
  intro t ht
  let E := energy ω k
  let x := fun l => pathPauliDisorderShell ω (k+1) (pathCoeffEquiv (k+1) l)
  have alg (ha : t/v∈A) : IsAlgebraic ℚ (windingPhase q (t/v)) := by
    by_contra htr
    let c := windingPhase q (t/v)
    have hC : c∈C := ⟨(q,⟨t/v,ha⟩),rfl⟩
    have hc := hconst c hC htr
    have hmem : c ∈ contactPhaseField x E t := IntermediateField.subset_adjoin ℚ _
      ⟨Sum.inl (i,j),relative_phase E i j hv.ne' hq t⟩
    have halg := isAlgebraic_algebraMap (A:=ℂ) (⟨c,hmem⟩ : contactPhaseField x E t)
    rcases ht with rfl | ⟨s,hsp,rfl⟩
    · exact hc.1 halg
    · exact hc.2 s hsp halg
  exact ⟨fun h => alg (Or.inl h),fun h => rational_winding_multiplier q _ h (alg (Or.inr h))⟩

#print axioms gaussian_contact_date_multipliers

/-- An algebraic elapsed scalar waiting time in units of the original
crossing time is rational. The normalization uses the crossing from
identity on this same realization of the Hamiltonian. -/
theorem gaussian_normalized_scalar_wait :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
        isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget K
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        let v := firstVisit H σ 0 (1/10)
        IsAlgebraic ℚ ((v-σ)/σ) → ¬ Irrational ((v-σ)/σ) := by
  filter_upwards [gaussian_contact_date_multipliers ∅ countable_empty] with ω hω
  filter_upwards [hω] with k hk
  intro K H P
  obtain ⟨σ,hσ,hcross,hpre,hdate⟩ := hk
  have hout : 1/10<orbitCircuitDistance H 0 σ := by
    by_contra! h
    obtain ⟨z,hz,C,hC,hfit⟩ := (hasProjectiveCircuitApproximation_iff_infDist ..).mpr h
    have hcheap : orbitCircuitDistance H P σ≤1/10 := (hasProjectiveCircuitApproximation_iff_infDist ..).mp
      ⟨z,hz,C,hC.trans (Nat.zero_le _),hfit⟩
    linarith only [hcheap,hcross]
  obtain ⟨_,hw⟩ := hdate σ hσ hout
  refine ⟨σ,hσ,hcross,hpre,?_⟩
  intro v ha hi
  let F := algebraicClosure ℚ ℝ
  have hvσ : (v-σ)/σ+1=v/σ := by
    rw [sub_div,div_self hσ.ne',sub_add_cancel]
  have hmem := F.inv_mem (F.add_mem (mem_algebraicClosure_iff.mpr ha) F.one_mem)
  rw [hvσ,inv_div] at hmem
  have hr := (hw σ (Or.inl rfl)).2 (mem_algebraicClosure_iff.mp hmem)
  obtain ⟨q,hq⟩ := not_not.mp hr
  apply hi
  refine ⟨q⁻¹-1,?_⟩
  change (q:ℝ)=σ/v at hq
  push_cast
  rw [hq,inv_div]
  linarith only [hvσ]

#print axioms gaussian_normalized_scalar_wait
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.ContactRatios
