import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Risk

/-! # Almost all the spectrum at an earlier detuning scale -/

open Matrix MvPolynomial MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
noncomputable section
open IsospectralFrames

/-- One exceptional set of levels suffices for the whole height box. -/
def Separated {I : Type} [Fintype I] (K D : ℕ) (E : I → ℝ) : Prop :=
  ∃ S : Finset I, S.card ≤ D/(4*K) ∧
    ∀ m : I → ℤ, m ≠ 0 → (∀ j ∈ S, m j = 0) → ∑ j, m j = 0 →
      (∀ j, (m j).natAbs ≤ D^K) → margin K D ≤ |∑ j, (m j : ℝ)*E j|

def bad (K : ℕ) : Set (Coordinates K → ℝ) :=
  let D : ℕ := 2^K
  {x | (∀ i, |x i| ≤ (D:ℝ)^2) ∧ x ∈ simpleEnsembleLocus (chainPauliFin_isHermitian K) ∧
    ¬ Separated K D (levels K x)}

/-- A small mode outside the deleted set must have an exceptional jet
strip unless the common squared determinant is itself small. -/
theorem bad_mass (K : ℕ) (hK : 4 ≤ K) :
    let D : ℕ := 2^K
    (Measure.pi fun _ : Coordinates K => gaussianReal 0 1) (bad K) ≤
      ENNReal.ofReal ((D:ℝ)⁻¹) + ENNReal.ofReal ((D:ℝ)⁻¹) := by
  intro D
  let L := K/2+1
  let B := D*(2*(1+2*L*D))
  have hD : 16 ≤ D := (by norm_num : 16 ≤ 2^4).trans (Nat.pow_le_pow_right (by norm_num) hK)
  have hkD : K ≤ D := Nat.lt_two_pow_self.le
  have hL : L ≤ K := by dsimp only [L]; omega
  have hD1 : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hd : 0 < (D:ℝ) := zero_lt_one.trans_le hD1
  let b := ((D:ℝ)^8)⁻¹
  let a := ((D:ℝ)^(1024*K^2*D))⁻¹
  let u := ((D:ℝ)^(64*K*D))⁻¹
  have hb : 0 < b := by dsimp only [b]; positivity
  have ha : 0 < a := by dsimp only [a]; positivity
  have hu : 0 < u := by dsimp only [u]; positivity
  obtain ⟨w,hw,_,_,hdet⟩ := short_detector_tail K
  let μ := Measure.pi fun _ : Coordinates K => gaussianReal 0 1
  let J := {x : Coordinates K → ℝ |
    ‖eval₂Hom GaussianInt.toComplex (realEmbed x) (pathDetector K L w)‖ < b^B}
  let F := finiteWitnesses K L (charges K D) w a u
  have hJ : μ J ≤ ENNReal.ofReal ((D:ℝ)⁻¹) :=
    (hdet b hb (inv_le_one_of_one_le₀ (one_le_pow₀ hD1))).trans
      (ENNReal.ofReal_le_ofReal (detector_risk hD (hL.trans hkD)))
  have hF : μ F ≤ ENNReal.ofReal ((D:ℝ)⁻¹) :=
    (gaussian_finite_witnesses K L (charges K D) w hw.bound ha hu
      (inv_le_one_of_one_le₀ (one_le_pow₀ hD1))).trans
      (ENNReal.ofReal_le_ofReal (strip_risk hD (by omega) (hL.trans hkD)))
  apply (measure_mono ?_).trans ((measure_union_le J F).trans (add_le_add hJ hF))
  rintro x ⟨hbox,hx,hbad⟩
  by_cases hj : x ∈ J
  · exact .inl hj
  right
  have hc : b^B ≤ ‖eval₂Hom GaussianInt.toComplex (realEmbed x) (pathDetector K L w)‖ :=
    le_of_not_gt hj
  have hd' := (determinant_price (show 1 ≤ K by omega) (by omega : 4 ≤ D) hL
    (column_price (by omega : 3 ≤ K) hL)).trans_le hc
  obtain ⟨S,hS,hresp⟩ := box_response hw.bound hx (sq_nonneg (D:ℝ)) hbox (D/(4*K)+1) ha hd'
  by_contra hnot
  apply hbad
  refine ⟨S,Nat.le_of_lt_succ hS,?_⟩
  intro m hm hzero hbal hheight
  by_contra! hsmall
  obtain ⟨i,v,hi,hr⟩ := hresp m hm hzero hbal
  apply hnot
  unfold F finiteWitnesses
  refine mem_iUnion₂.mpr ⟨m,mem_charges hheight,mem_iUnion₂.mpr
    ⟨i,Finset.mem_univ _,hx,?_,?_⟩⟩
  · rw [sortedMode_nil]
    exact hsmall.trans_le (margin_le (by omega : 1 ≤ D) hL)
  · simpa only [hi,Option.getD_some] using hr

#print axioms bad_mass
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
