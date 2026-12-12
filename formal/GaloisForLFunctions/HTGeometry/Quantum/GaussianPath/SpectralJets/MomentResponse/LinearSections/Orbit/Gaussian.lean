import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Orbit.Section
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Orbit.Words
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Separation

/-! # One actual spectrum with exponentially separated Fourier words

Perturb by a fresh independent Gaussian field. The sum of the
matching errors for the two opposite perturbations is controlled
by spectral spread, so the same selected labels suffice for every
word. The exceptional probabilities are summable over prefixes. -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Orbit
noncomputable section
open FiniteDates
open Matrix MeasureTheory ProbabilityTheory Filter Dephasing.PairedFields
open Dephasing.PairedFields.SpectralEdge
open scoped ENNReal
variable {n : ℕ}

def fails (n : ℕ) : Set (Coeff n) :=
  {x | ¬sectionAt (n+2) (generator x).2.isHermitian.eigenvalues (r (n+2)^19)}

theorem measurable_fails (n : ℕ) : MeasurableSet (fails n) := by
  let K := n+2
  let e := Fintype.equivFin (Fin K → Bool)
  have hc : Continuous (fun x : Coeff n => (generator x).val) := by
    simp only [generator,pathHamiltonian_eq_sum]
    fun_prop
  have hg : Continuous (fun x : Coeff n => Matrix.reindex e e (generator x).val) :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply (e.symm j)).comp ((continuous_apply (e.symm i)).comp hc)
  let E (x : Coeff n) := (generator x).2.isHermitian.eigenvalues
  let F (x : Coeff n) := sortedTuple (((generator x).2.isHermitian.reindex e).eigenvalues)
  have hf : Continuous F := continuous_sortedTuple_eigenvalues hg _
  have heq : fails n = {x | sectionAt K (F x) (r K^19)}ᶜ := by
    ext x
    change (¬sectionAt _ (E x) _) ↔ (¬sectionAt _ (F x) _)
    unfold F
    rw [sortedTuple_eigenvalues_reindex e (generator x).2.isHermitian]
    have ht := relabel (K:=K) (E x ∘ e.symm) (Tuple.sort (E x ∘ e.symm)) (r K^19)
    exact not_congr ((ht.trans (relabel _ e.symm _)).symm)
  rw [heq]
  exact (measurable_section _ hf _).compl

private theorem prediction {h : Coeff n} {f : Fin (n+2) → (Fin (n+2) → Bool)}
    {S : Finset (Fin (n+2))} {ρ : ℝ} (hr : 0 < ρ)
    (hctrl : Controls (sites (WithLp.toLp 2 h) f) S (ρ^8)) (a : ℝ) :
    (fieldLaw n).real {g | ¬separated S (predicted h g a (ρ^10) f) (2*ρ^19)} ≤
      (7:ℝ)^(n+2)*(2*ρ) := by
  let B := (charges (n+2)).filter fun m => m ≠ 0 ∧ ∀ j ∈ S, m j = 0
  let E (m : Fin (n+2) → ℤ) :=
    {g : Coeff n | |form (predicted h g a (ρ^10) f) m| < 2*ρ^19}
  have hsub : {g | ¬separated S (predicted h g a (ρ^10) f) (2*ρ^19)} ⊆ ⋃ m ∈ B, E m := by
    intro g hg
    change ¬separated _ _ _ at hg
    unfold separated at hg
    push Not at hg
    obtain ⟨m,hm,hn,hz,hval⟩ := hg
    exact Set.mem_iUnion₂.mpr ⟨m,mem_filter.mpr ⟨hm,hn,hz⟩,hval⟩
  have hp (m) (hm : m ∈ B) : (fieldLaw n).real (E m) ≤ 2*ρ := by
    obtain ⟨_,hn,hz⟩ := mem_filter.mp hm
    obtain ⟨l,hl⟩ := vector_large (by positivity) hctrl m hn hz
    dsimp only [E]
    simp_rw [eval_form]
    apply affine_price _ _ l (by positivity)
    · rw [abs_mul,abs_of_pos (by positivity : 0 < ρ^10)]
      exact mul_pos (by positivity) ((by positivity : 0 < ρ^8).trans_le hl)
    · rw [abs_mul,abs_of_pos (by positivity : 0 < ρ^10)]
      calc
        _ = 2*ρ*(ρ^10*ρ^8) := by ring
        _ ≤ _ := by gcongr
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le B E).trans _)
  apply (sum_le_sum hp).trans
  rw [sum_const,nsmul_eq_mul]
  have hc : B.card ≤ 7^(n+2) := (card_filter_le ..).trans_eq (charges_size _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

private theorem slice (hn : 3 ≤ n+2) {a : ℝ} (ha : 0 ≤ a)
    (h : Coeff n) (hh : prepared n h) :
    let K := n+2
    let b := r K^10
    let ε := r K^19/(K:ℝ)^2
    (fieldLaw n).real {g | let x : FieldPair n := fun i => (h i,g i)
      rotated a b x ∈ fails n ∧ excess a b x < ε} ≤ 1/(K:ℝ)^2 := by
  intro K b ε
  obtain ⟨f,_,S,hS,hctrl⟩ := select h hh
  apply le_trans _ ((prediction (r_pos K) hctrl a).trans (forms_price (by omega)))
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro g ⟨hmiss,he⟩ hsep
  let x : FieldPair n := fun i => (h i,g i)
  choose k hk using fun i => match_energy ha b x (f i)
  have hp (i) : |(generator (rotated a b x)).2.isHermitian.eigenvalues (k i) -
      predicted h g a b f i| ≤ ε := (hk i).trans he.le
  have he' : (K:ℝ)^2 * ε ≤ r K^19 := by
    dsimp only [ε]
    exact (mul_div_cancel₀ _ (by positivity : (K:ℝ)^2 ≠ 0)).le
  exact hmiss ⟨S,k,hS,separated_approx hn hsep hp he'⟩

theorem failure_price : ∀ᶠ k : ℕ in atTop,
    (fieldLaw (k+1)).real (fails (k+1)) ≤ (149+Disorder.factor)*(1/((k+3:ℕ):ℝ)^2) := by
  filter_upwards [section_price] with k hk
  let n := k+1
  let K := n+2
  have hK : 3 ≤ K := by unfold K n; omega
  have hr := r_pos K
  have hε : 0 < r K^19/(K:ℝ)^2 := by positivity
  have h := rotated_price (fails n) {x | ¬prepared n x} (measurable_fails n) hr
    (r_le K) hε (by positivity : 0 ≤ 1/(K:ℝ)^2) (error_price hK (field_count n))
    (fun _ ha x hx => slice hK ha x (not_not.mp hx))
  apply h.trans ((add_le_add (add_le_add hk le_rfl) le_rfl).trans ?_)
  change (147+Disorder.factor)*(1/(K:ℝ)^2) + 1/(K:ℝ)^2 + 1/(K:ℝ)^2 ≤
    (149+Disorder.factor)*(1/(K:ℝ)^2)
  exact le_of_eq (by ring)

theorem gaussian_separation :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H := isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω (k+1))
      sectionAt K H.isHermitian.eigenvalues (r K^19) := by
  let F k := (fun ω l => pathPauliDisorderShell ω (k+1) l) ⁻¹' fails (k+1)
  obtain ⟨N,hN⟩ := eventually_atTop.1 failure_price
  let A k := if N ≤ k then F k else ∅
  let C := 149+Disorder.factor
  have hm (k : ℕ) : pathPauliDisorderLaw (A k) ≤ ENNReal.ofReal (C*(1/((k+3:ℕ):ℝ)^2)) := by
    by_cases h : N ≤ k
    · rw [show A k = F k by simp only [A,if_pos h]]
      unfold F
      rw [(BlockDilations.prefix_measure (k+1)).measure_preimage
        (measurable_fails _).nullMeasurableSet]
      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans
        (ENNReal.ofReal_le_ofReal (hN k h))
    · rw [show A k = ∅ by simp only [A,if_neg h],measure_empty]
      exact bot_le
  have hs := (summable_nat_add_iff 3).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2))
  have h : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k in atTop, ω ∉ A k := by
    apply ae_eventually_notMem
    exact ne_top_of_le_ne_top (hs.mul_left C).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hm)
  filter_upwards [h] with ω hw
  filter_upwards [hw,eventually_ge_atTop N] with k hk hn
  rw [show A k = F k by simp only [A,if_pos hn]] at hk
  exact not_not.mp hk

#print axioms failure_price
#print axioms gaussian_separation

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Orbit
