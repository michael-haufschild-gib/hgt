import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Collisions.Maximum.PhysicalLaw
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.GaussianRate
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.PhysicalTolerance
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.GeodesicPacking

/-! # A fixed-tolerance fraction of the true peak on every pair clock -/
open Filter MeasureTheory Set Topology
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions.Maximum
noncomputable section
open SharpOccupation AdaptiveSampling
open private measurable_visitSet from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.GeodesicPacking
open private prefix_real from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.BoxLaw

/-- Deletion of one possibly resonant coordinate leaves a rate below
(4/5)^D even at D/[7(K+1)] gates at the prescribed physical error. -/
theorem gaussian_seventh_clock_fraction :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      ∀ a τ : ℝ, τ≠0 → ∀ᶠ M : ℕ in atTop, ∀ s ≤ 2^K/(7*(K+1)),
        (timeLaw a τ M).real (visitSet H s (1/10)) < (4/5:ℝ)^(2^K:ℕ) := by
  let x : ℝ := 1/30
  have hx : x∈Ioo (0:ℝ) (1/2) := by norm_num [x]
  have he : 1/10 ≤ zeroGateArcTolerance x := (by norm_num [x] : 1/10 ≤ 3*x).trans
    (three_mul_le_arcTolerance hx.1.le (by norm_num [x]))
  have hlog : Real.log x+32*Real.log 2/(7:ℕ) < Real.log (4/5) := by
    have h := Real.log_lt_log (by norm_num [x] : 0 < x^7*(2:ℝ)^32)
      (by norm_num [x] : x^7*(2:ℝ)^32 < (4/5:ℝ)^7)
    rw [Real.log_mul (by norm_num [x]) (by norm_num),Real.log_pow,Real.log_pow,Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at *
    linarith only [h]
  filter_upwards [gaussian_hilbert_budget] with ω ho
  filter_upwards [ho 7 (by decide) x hx (4/5) (by norm_num) hlog] with k hk
  intro K H a τ hτ
  filter_upwards [hk a τ hτ] with M hM s hs
  refine (measureReal_mono (μ:=timeLaw a τ M) ?_).trans_lt (hM s hs)
  rintro t ⟨z,hz,C,hC,hfit⟩
  exact ⟨z,hz,C,hC,hfit.trans he⟩

private theorem tick_miss {K : ℕ} (H : selfAdjoint (Register K)) (s : ℕ) (a τ : ℝ)
    (M : ℕ) (h : (timeLaw a τ M).real (visitSet H s (1/10)) < 1) :
    ∃ j : ℕ, a+(j:ℝ)*τ∉visitSet H s (1/10) := by
  by_contra! hall
  have hmass := prefix_real (fun j : ℕ => a+(j:ℝ)*τ) (measurable_visitSet H s (1/10)) M
  change (timeLaw a τ M).real (visitSet H s (1/10))=_ at hmass
  have hcount : countTicks (fun j : ℕ => a+(j:ℝ)*τ∈visitSet H s (1/10)) (M+1)=M+1 := by
    rw [countTicks,Finset.filter_eq_self.mpr (fun i _ => hall i),Finset.card_range]
  rw [hmass,hcount,Nat.cast_succ,div_self (by positivity)] at h
  exact h.false

private theorem pair_turn {I : Type*} (w : I→ℝ) (i j : I) (h : w i≠w j) (m n : ℕ) :
    let τ := 1/|w i-w j|
    flow w ((m:ℝ)*τ+(n:ℝ)*τ) i=flow w ((m:ℝ)*τ+(n:ℝ)*τ) j := by
  intro τ
  apply sub_eq_zero.mp
  rw [flow,flow,←AddCircle.coe_sub,←mul_sub]
  apply (AddCircle.coe_eq_zero_iff 1).mpr
  rcases lt_or_gt_of_ne h with hlo|hhi
  · refine ⟨-((m+n:ℕ):ℤ),?_⟩
    dsimp only [τ]
    rw [abs_of_neg (sub_neg.mpr hlo),zsmul_eq_mul,mul_one]
    push_cast
    field_simp [sub_ne_zero.mpr h]
    ring
  · refine ⟨((m+n:ℕ):ℤ),?_⟩
    dsimp only [τ]
    rw [abs_of_pos (sub_pos.mpr hhi),zsmul_eq_mul,mul_one]
    push_cast
    field_simp [sub_ne_zero.mpr h]

private theorem low_or_rotation {K D m s : ℕ} (h : (245*(K+1)+1)*(s+1) < m) :
    s ≤ D/(7*(K+1)) ∨ 35*D+s < m := by
  by_cases he : s ≤ D/(7*(K+1))
  · exact Or.inl he
  right
  have hd := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 7*(K+1))).mp (lt_of_not_ge he)
  apply lt_of_le_of_lt _ h
  calc 35*D+s ≤ 35*(s*(7*(K+1)))+s := Nat.add_le_add_right (Nat.mul_le_mul_left 35 hd.le) s
       _ = (245*(K+1)+1)*s := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- Every specified spectral pair has arbitrarily late fixed-tenth
collisions defeating all budgets below the true maximum divided by
245(K+1)+1, up to one gate. -/
theorem gaussian_every_pair_fixed_tenth_peak :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let w := fun l => -H.2.isHermitian.eigenvalues l/(2*Real.pi)
      ∃ m : ℕ, IsRecurrentOrbitCircuitMaximumAt H (1/10) m ∧
        ∀ (s : ℕ) (a : ℝ), (s ≤ 2^K/(7*(K+1)) ∨ 35*2^K+s < m ∨ (245*(K+1)+1)*(s+1) < m) →
          ∀ i j : Fin K→Bool, i≠j → ∃ t, max 0 a < t ∧ flow w t i=flow w t j ∧
            ¬HasProjectiveCircuitApproximation K (1/10) s (unitaryEvolution H.val t) := by
  filter_upwards [gaussian_seventh_clock_fraction,gaussian_collision_recurrent_maxima,
    gaussian_path_all_prefixes_maximally_projective] with ω hfreq hmax hspec
  filter_upwards [hfreq] with k hk
  intro K H w
  obtain ⟨m,_,hm,_,_,hr⟩ := hmax k (1/10) (by norm_num)
  refine ⟨m,hm,?_⟩
  intro s a h i j hij
  have hab : s ≤ 2^K/(7*(K+1)) ∨ 35*2^K+s < m :=
    h.elim Or.inl (fun h => h.elim Or.inr low_or_rotation)
  rcases hab with hlow|hhigh
  swap
  · exact hr a s hhigh i j hij
  have hw : w i≠w j := by
    intro he
    apply (hspec k).injective.ne hij
    exact neg_inj.mp ((div_left_inj' (by positivity : 2*Real.pi≠0)).mp he)
  let τ := 1/|w i-w j|
  have ht : 0 < τ := one_div_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hw))
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 a/τ)
  obtain ⟨M,hM⟩ := (hk ((n:ℝ)*τ) τ ht.ne').exists
  have hm₀ := (hM s hlow).trans (pow_lt_one₀ (by norm_num) (by norm_num) (by positivity))
  obtain ⟨l,hl⟩ := tick_miss H s _ _ M hm₀
  exact ⟨_,((div_lt_iff₀ ht).mp hn).trans_le (le_add_of_nonneg_right (by positivity)),pair_turn w i j hw n l,hl⟩

#print axioms gaussian_seventh_clock_fraction
#print axioms gaussian_every_pair_fixed_tenth_peak
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions.Maximum
