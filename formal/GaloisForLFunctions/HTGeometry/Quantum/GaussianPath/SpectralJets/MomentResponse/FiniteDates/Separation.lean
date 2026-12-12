import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Affine
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Base
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Matching

/-! # A well separated section of the physical spectrum

One perturbation handles all short integer charges on the same set
of levels. The exceptional probabilities are summable over prefixes. -/

open Matrix Finset MeasureTheory ProbabilityTheory
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
open Dephasing.PairedFields Dephasing.PairedFields.SpectralEdge
noncomputable section
open scoped ENNReal
open Filter

def rejected (n d : ℕ) (δ : ℝ) : Set (Coeff n) :=
  {x | ¬rich d (generator x).2.isHermitian.eigenvalues δ}

theorem rejected_measurable (n d : ℕ) (δ : ℝ) : MeasurableSet (rejected n d δ) := by
  let e := Fintype.equivFin (Fin (n+2) → Bool)
  have hc : Continuous (fun x : Coeff n => (generator x).val) := by
    simp only [generator,pathHamiltonian_eq_sum]
    fun_prop
  have hg : Continuous (fun x : Coeff n => Matrix.reindex e e (generator x).val) := by
    exact continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply (e.symm j)).comp ((continuous_apply (e.symm i)).comp hc)
  let E (x : Coeff n) := (generator x).2.isHermitian.eigenvalues
  let F (x : Coeff n) := sortedTuple (((generator x).2.isHermitian.reindex e).eigenvalues)
  have hf : Continuous F := continuous_sortedTuple_eigenvalues hg _
  have heq : rejected n d δ = {x | rich d (F x) δ}ᶜ := by
    ext x
    change (¬rich _ (E x) _) ↔ (¬rich _ (F x) _)
    unfold F
    rw [sortedTuple_eigenvalues_reindex e (generator x).2.isHermitian]
    have ht := rich_relabel (K:=d) (E x ∘ e.symm) (Tuple.sort (E x ∘ e.symm)) δ
    exact not_congr ((ht.trans (rich_relabel _ e.symm _)).symm)
  rw [heq]
  exact (rich_measurable _ hf _).compl

def misses (n : ℕ) := rejected n (n+2) (scale (n+2)^19)

theorem misses_measurable (n : ℕ) : MeasurableSet (misses n) :=
  rejected_measurable n _ _

private theorem slice_bound {n : ℕ} (hn : 3 ≤ n+2) {a : ℝ} (ha : 0 ≤ a)
    (h : Coeff n) (hh : regular n h) :
    let r := scale (n+2)
    let b := r^10
    let ε := r^19/((n+2:ℕ):ℝ)^2
    (fieldLaw n).real {g | let x : FieldPair n := fun i => (h i,g i)
      rotated a b x ∈ misses n ∧ excess a b x < ε} ≤ 1/((n+2:ℕ):ℝ)^2 := by
  intro r b ε
  obtain ⟨hi,hd,hsize⟩ := hh
  obtain ⟨f,_,hgood⟩ := local_selection (WithLp.toLp 2 h) hi hd hsize
  obtain ⟨S,hS,hctrl⟩ := hgood 8 (by norm_num)
  have hc : resolution (n+2) 8 = r^8 := by
    unfold r
    rw [resolution,scale,div_pow,one_pow,←pow_mul]
    congr 2
    ring
  rw [hc] at hctrl
  have hr : 0 < r := scale_pos _
  apply le_trans _ ((prediction_price hr hctrl a).trans (charge_price hn))
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro g ⟨hmiss,he⟩ hsep
  let x : FieldPair n := fun i => (h i,g i)
  choose k hk using fun i => match_energy ha b x (f i)
  have hp (i) : |(generator (rotated a b x)).2.isHermitian.eigenvalues (k i) -
      predicted h g a b f i| ≤ ε := (hk i).trans he.le
  have he' : ((n+2:ℕ):ℝ)^2 * ε ≤ r^19 := by
    dsimp only [ε]
    exact (mul_div_cancel₀ _ (by positivity : ((n+2:ℕ):ℝ)^2 ≠ 0)).le
  exact hmiss ⟨S,k,hS,spaced_approx hsep hp he'⟩

/-- A sliced estimate suffices on regular base points. The exceptional
set for the final field is measurable even if the base selection is not. -/
theorem rotated_price {n : ℕ} (R B : Set (Coeff n)) (hR : MeasurableSet R)
    {r ε c : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hε : 0 < ε) (hc : 0 ≤ c)
    (hpay : 4*(r^10)^2*((2:ℝ)^(n+2))^2*Real.sqrt (Fintype.card (PathLabel n))/ε ≤ c)
    (hslice : ∀ a : ℝ, 0 ≤ a → ∀ h ∉ B,
      (fieldLaw n).real {g | let x : FieldPair n := fun i => (h i,g i)
        rotated a (r^10) x ∈ R ∧ excess a (r^10) x < ε} ≤ c) :
    (fieldLaw n).real R ≤ (fieldLaw n).real B + c + c := by
  let b := r^10
  let a := Real.sqrt (1-b^2)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hab : a^2+b^2 = 1 := by
    have hle : b^2 ≤ 1 := pow_le_one₀ (by unfold b; positivity) (pow_le_one₀ hr.le hr')
    unfold a
    rw [Real.sq_sqrt (sub_nonneg.mpr hle)]
    ring
  let F := rotated (n:=n) a b ⁻¹' R
  let Z := {x : FieldPair n | ε ≤ excess a b x}
  let D := toMeasurable (pairLaw n) Z
  let G := F \ D
  have hf : MeasurableSet F := hR.preimage (rotated_law n hab).measurable
  have hd : (pairLaw n).real D ≤ c := by
    unfold D Measure.real
    rw [measure_toMeasurable]
    exact (excess_price n ha hab hε).trans hpay
  have hg : (pairLaw n).real G ≤ (fieldLaw n).real B + c := by
    apply sliced_field_bound _ (hf.diff (measurableSet_toMeasurable ..)) _ hc
    intro h hh
    apply le_trans _ (hslice a ha h hh)
    exact measureReal_mono (fun g hg => ⟨hg.1,lt_of_not_ge fun he =>
      hg.2 (subset_toMeasurable _ _ he)⟩)
  have hsub : F ⊆ G ∪ D := by
    intro x hx
    by_cases h : x ∈ D
    · exact Or.inr h
    · exact Or.inl ⟨hx,h⟩
  have heq : (fieldLaw n).real R = (pairLaw n).real F :=
    ((rotated_law n hab).measureReal_preimage hR.nullMeasurableSet).symm
  rw [heq]
  exact (measureReal_mono hsub).trans ((measureReal_union_le ..).trans (add_le_add hg hd))

theorem misses_price (k : ℕ) :
    (fieldLaw (k+1)).real (misses (k+1)) ≤ 148*(1/((k+3:ℕ):ℝ)^2) := by
  let n := k+1
  let K := n+2
  have hK : 3 ≤ K := by unfold K n; omega
  have hp : 0 < K := by omega
  have hr := scale_pos K
  have hε : 0 < scale K^19/(K:ℝ)^2 := by positivity
  have h := rotated_price (misses n) {x | ¬regular n x} (misses_measurable n) hr
    (scale_le (by omega)) hε (by positivity : 0 ≤ 1/(K:ℝ)^2) (rotation_price hK (field_count n))
    (fun _ ha x hx => slice_bound hK ha x (not_not.mp hx))
  apply h.trans ((add_le_add (add_le_add (regular_price k) le_rfl) le_rfl).trans ?_)
  change 146*(1/(K:ℝ)^2) + 1/(K:ℝ)^2 + 1/(K:ℝ)^2 ≤ 148*(1/(K:ℝ)^2)
  exact le_of_eq (by ring)

theorem gaussian_section :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H := isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω (k+1))
      rich K H.isHermitian.eigenvalues (scale K^19) := by
  let F k := (fun ω l => pathPauliDisorderShell ω (k+1) l) ⁻¹' misses (k+1)
  have hm (k : ℕ) : pathPauliDisorderLaw (F k) ≤ ENNReal.ofReal (148*(1/((k+3:ℕ):ℝ)^2)) := by
    unfold F
    rw [(BlockDilations.prefix_measure (k+1)).measure_preimage
      (misses_measurable _).nullMeasurableSet]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans
      (ENNReal.ofReal_le_ofReal (misses_price k))
  have hs := (summable_nat_add_iff 3).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2))
  have h : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k in atTop, ω ∉ F k := by
    apply ae_eventually_notMem
    exact ne_top_of_le_ne_top (hs.mul_left 148).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hm)
  filter_upwards [h] with ω hw
  filter_upwards [hw] with k hk
  exact not_not.mp hk

#print axioms gaussian_section
#print axioms misses_price
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
