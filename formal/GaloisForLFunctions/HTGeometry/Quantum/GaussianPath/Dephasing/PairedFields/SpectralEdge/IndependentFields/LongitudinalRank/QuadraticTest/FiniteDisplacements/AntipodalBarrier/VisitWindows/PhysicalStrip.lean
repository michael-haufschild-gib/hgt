import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.AntipodalBarrier.VisitWindows.SeparatedLifts
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.AntipodalBarrier.VisitWindows.FiberAngles

/-! # A superlinear interval of missed scalar visits after one microscopic field shift -/

open Matrix Finset MeasureTheory Filter Real Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
open PrecisionReturns.Winding.Subperiods.Midpoint SharpOccupation EmptyVisitFlux
open private shift_difference from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.DeletionPrice
noncomputable section

private theorem shifted_distance_continuous {n : ℕ} (h : Coeff n) (q : PathLabel n) (s : ℕ) :
    Continuous (fun z : ℝ×ℝ => orbitCircuitDistance (generator (shift h q z.1)) s z.2) := by
  have he (x : ℝ) : (generator (shift h q x)).val=(x:ℂ) • finitePauliMatrix (pathWord q)+(generator h).val :=
    sub_eq_iff_eq_add.mp (shift_difference h q x)
  unfold orbitCircuitDistance
  simp_rw [he]
  exact (Metric.continuous_infDist_pt _).comp (continuous_unitaryEvolution.comp
    (((Complex.continuous_ofReal.comp continuous_fst).smul continuous_const |>.add continuous_const).prodMk continuous_snd))

private theorem scalar_gap_lift {N : ℕ} (H : selfAdjoint (Register N)) (i j : Fin N→Bool)
    (t : ℝ) (ht : orbitCircuitDistance H 0 t≤1/10) :
    ∃ m : ℤ, |t*(-H.2.isHermitian.eigenvalues i/(2*π))-t*(-H.2.isHermitian.eigenvalues j/(2*π))-(m:ℝ)|≤physicalArc (1/10) := by
  have hlo : (0:ℝ)<1/10 := by norm_num
  have hhi : (1/10:ℝ)<sqrt 2 := (by norm_num : (1/10:ℝ)<1).trans_le (one_le_sqrt.mpr (by norm_num))
  obtain ⟨a,z,hz⟩ := (arc_iff_lifted (physicalArc_spec hlo hhi).1.1.le).mp
    ((physical_visit H hlo hhi t).mpr ((hasProjectiveCircuitApproximation_iff_infDist ..).mpr ht))
  refine ⟨z i-z j,?_⟩
  rw [Int.cast_sub,abs_le]
  constructor <;> linarith only [(hz i).1,(hz i).2,(hz j).1,(hz j).2]

/-- In a compact time strip, a relabeling between the endpoint fibers
forces a missed field whenever every single fiber has one winding class. -/
private theorem strip_hole {ι : Type*} (F : ℝ×ℝ→ℝ) (G : ι→ℝ×ℝ→ℝ) (d t L e r : ℝ)
    (hL : 0≤L) (hF : Continuous F) (hG : ∀ i, Continuous (G i)) (ht : F (0,t)≤e)
    (hlift : ∀ i z, F z≤e → ∃ k : ℤ, |G i z-(k:ℝ)|≤r)
    (hmove : ∀ w, ∃ i, 1 < |G i (d,w)-G i (0,t)|)
    (hclose : ∀ x∈uIcc 0 d, ∀ a b, |b-a|≤2*L → F (x,a)≤e → F (x,b)≤e →
      ∀ i, |G i (x,b)-G i (x,a)|<1-2*r) :
    ∃ x∈uIcc 0 d, ∀ u : ℝ, |u-t|≤L → e<F (x,u) := by
  let I := uIcc 0 d
  let J := Icc (t-L) (t+L)
  let Q := (I ×ˢ J) ∩ {z | F z≤e}
  have hQ : IsCompact Q := (isCompact_uIcc.prod isCompact_Icc).inter_right (isClosed_le hF continuous_const)
  have h₀ : (0,t)∈Q := ⟨⟨left_mem_uIcc,sub_le_self _ hL,le_add_of_nonneg_right hL⟩,ht⟩
  by_contra! hfull
  have hcov : I ⊆ Prod.fst '' Q := by
    intro x hx
    obtain ⟨u,hu,h⟩ := hfull x hx
    obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
    exact ⟨(x,u),⟨⟨hx,by change t-L≤u ∧ u≤t+L; constructor <;> linarith only [hu₁,hu₂]⟩,h⟩,rfl⟩
  obtain ⟨⟨y,w⟩,hw,hy⟩ := hcov (show d∈I from right_mem_uIcc)
  change y=d at hy
  subst y
  obtain ⟨i,hi⟩ := hmove w
  obtain ⟨x,hx,a,b,ha,hb,hfar⟩ := separated_lifts_share_field hQ isPreconnected_uIcc hcov (hG i)
    (fun z hz => hlift i z hz.2) h₀ hw left_mem_uIcc right_mem_uIcc hi
  have ha' : t-L≤a ∧ a≤t+L := ha.1.2
  have hb' : t-L≤b ∧ b≤t+L := hb.1.2
  have hspan : |b-a|≤2*L := abs_le.mpr ⟨by linarith only [ha'.2,hb'.1],by linarith only [ha'.1,hb'.2]⟩
  exact (hclose x hx a b hspan ha.2 hb.2 i).not_ge hfar

private theorem interval_abs {x d : ℝ} (hx : x∈uIcc 0 d) : |x|≤|d| := by
  rcases le_total 0 d with hp|hp
  · rw [uIcc_of_le hp] at hx
    rw [abs_of_nonneg hp,abs_of_nonneg hx.1]; exact hx.2
  · rw [uIcc_of_ge hp] at hx
    rw [abs_of_nonpos hp,abs_of_nonpos hx.2]; exact neg_le_neg hx.1

private theorem product_small {K δ η h x : ℝ} (hK : 1≤K) (hδ : 0<δ) (hη : 0<η)
    (hsize : δ/η≤K) (hl : |h|≤δ*K^(65/64:ℝ)) (hx : |x|≤1/K^16) : |h| * |x|≤η := by
  have hK₀ := zero_lt_one.trans_le hK
  have htime := hl.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hK (by norm_num : (65/64:ℝ)≤2)) hδ.le)
  rw [rpow_two] at htime
  apply (mul_le_mul htime hx (abs_nonneg _) (by positivity)).trans
  have hp : K^3≤K^16 := pow_le_pow_right₀ hK (by decide)
  have hs := (div_le_iff₀ hη).mp hsize
  calc
    δ*K^2*(1/K^16) ≤ δ*K^2*(1/K^3) := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (pow_pos hK₀ 3) hp) (by positivity)
    _ = δ/K := by field_simp [hK₀.ne']
    _ ≤ η := (div_le_iff₀ hK₀).mpr (by linarith only [hs])

/-- At every sufficiently late scalar visit t a field perturbation from
the specified interval erases all scalar visits in a time window of radius
c K^(65/64) around t. All nearby dates may be reoptimized. -/
theorem gaussian_missing_scalar_window :
    ∃ c>0, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let h := (pathPauliDisorderShell ω n).ofLp
      ∀ (v : Fin (n+2)) (d t : ℝ), |d| ≤ 1/K^16 → 8*(2*π+1)*K^17 < |d*t| →
        orbitCircuitDistance (generator h) 0 t ≤ 1/10 →
        ∃ x∈uIcc 0 d, ∀ u : ℝ, |u-t|≤c*K^(65/64:ℝ) →
          1/10 < orbitCircuitDistance (generator (shift h (.inl (v,2)) x)) 0 u := by
  obtain ⟨δ,hδ,η,hη,hfib⟩ := gaussian_fiber_angles
  let N (n : ℕ) : ℝ := (n+2:ℕ)
  have htop : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  refine ⟨δ/2,half_pos hδ,?_⟩
  filter_upwards [hfib,gaussian_unwrapped_gap_motion] with ω hf hg
  filter_upwards [hf,hg,htop.eventually (eventually_ge_atTop (δ/η))] with n hn hgap hsize
  intro K h v d t hd hdt ht
  let q : PathLabel n := .inl (v,2)
  let L := δ/2*K^(65/64:ℝ)
  let F (x : ℝ) := generator (shift h q x)
  let g (i j : Fin (n+2)→Bool) (z : ℝ×ℝ) := z.2*(-energy (shift h q z.1) i/(2*π))-z.2*(-energy (shift h q z.1) j/(2*π))
  have hL : 0≤L := by dsimp only [L]; positivity
  have hK : 1≤K := by dsimp only [K]; exact_mod_cast (show 1≤n+2 by omega)
  apply strip_hole (fun z => orbitCircuitDistance (F z.1) 0 z.2)
    (fun ij : (Fin (n+2)→Bool)×(Fin (n+2)→Bool) => g ij.1 ij.2) d t L (1/10) (physicalArc (1/10)) hL
    (shifted_distance_continuous h q 0)
  · rintro ⟨i,j⟩
    exact (continuous_snd.mul (((energy_lipschitz h q i).continuous.comp continuous_fst).neg.div_const _)).sub
      (continuous_snd.mul (((energy_lipschitz h q j).continuous.comp continuous_fst).neg.div_const _))
  · change orbitCircuitDistance (generator (shift h q 0)) 0 t≤1/10
    rwa [shift_zero]
  · rintro ⟨i,j⟩ z
    exact scalar_gap_lift (F z.1) i j z.2
  · intro w
    have hd₀ : d≠0 := by
      intro he
      rw [he,zero_mul,abs_zero] at hdt
      exact (show 0≤8*(2*π+1)*K^17 by positivity).not_gt hdt
    obtain ⟨i,_,j,_,hm⟩ := hgap v d hd₀ hd t w (2*π) two_pi_pos.le hdt ∅ (by simp only [Finset.card_empty,Nat.cast_zero]; positivity)
    refine ⟨(i,j),?_⟩
    have he : g i j (d,w)-g i j (0,t)= -(w*(energy (shift h q d) i-energy (shift h q d) j)-t*(energy h i-energy h j))/(2*π) := by
      dsimp only [g]; rw [shift_zero]; ring
    change 1 < |g i j (d,w)-g i j (0,t)|
    rwa [he,abs_div,abs_neg,abs_of_pos two_pi_pos,lt_div_iff₀ two_pi_pos,one_mul]
  · intro x hx a b hl ha hb ij
    have hl' : |b-a|≤δ*K^(65/64:ℝ) := hl.trans_eq (by dsimp only [L]; ring)
    have hsmall := product_small hK hδ hη hsize hl' ((interval_abs hx).trans hd)
    obtain ⟨i,j⟩ := ij
    have hclose := hn q x a b hl' hsmall ha hb i j
    have he : g i j (x,b)-g i j (x,a)= -((b-a)*(energy (shift h q x) i-energy (shift h q x) j)/(2*π)) := by
      dsimp only [g]; ring
    change |g i j (x,b)-g i j (x,a)| < _
    rwa [he,abs_neg]

#print axioms gaussian_missing_scalar_window
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
