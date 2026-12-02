import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.PartialObservations.RationalReadings
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.PartialObservations.FieldCells
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.PartialObservations.TemplateDiameter
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.SpectralShape.Forecasts.PhysicalWindows

/-! # Recovering a withheld Gaussian field from a trimmed late-date reading -/

open MeasureTheory Set Function Finset Filter
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
open ReturnExcursions.SpectralShape
noncomputable section

/-- All observed coefficients except the longitudinal field at v. -/
abbrev Visible {n : ℕ} (v : Fin (n+2)) := {i : PathLabel n // i≠.inl (v,2)}

def visibleFields {n : ℕ} (v : Fin (n+2)) (h : Coeff n) : Visible v → ℝ := fun i => h i.val

/-- A single cell resolves a template if its rational reconstructions
are nonempty and all lie close to the observed field. -/
def cellReading {n : ℕ} (v : Fin (n+2)) (m : (Visible v→ℝ)→(Fin (n+2)→Bool)→ℝ)
    (A ρ : ℝ) (j : Cell (n+2)) :=
  let K : ℝ := (n+2:ℕ)
  let p : PathLabel n := .inl (v,2)
  let hcount := (2:ℝ)^(n+2)/(2*K^17)
  resolvedReading p (candidateReadings p (m ∘ visibleFields v) (cellCenter _ j) (1/(2*K^16)) (A+1) hcount)
    (fun z => (z 0:ℝ)) ρ

theorem cell_price {n : ℕ} (v : Fin (n+2)) (m : (Visible v→ℝ)→(Fin (n+2)→Bool)→ℝ)
    (hm : Measurable m) (A ρ : ℝ) (hρ : 0≤ρ) (j : Cell (n+2)) :
    pathPauliDisorderLaw.real {ω | (pathPauliDisorderShell ω n).ofLp∈cellReading v m A ρ j}≤2*ρ := by
  let p : PathLabel n := .inl (v,2)
  let M := m ∘ visibleFields v
  let B := (2:ℝ)^(n+2)/(2*((n+2:ℕ):ℝ)^17)
  let R := candidateReadings p M (cellCenter _ j) (1/(2*((n+2:ℕ):ℝ)^16)) (A+1) B
  have hv : Measurable (visibleFields v) := measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  have hR (z) : MeasurableSet (R z) := measurable_candidates p M
    (fun i => (measurable_pi_apply i).comp (hm.comp hv)) _ _ _ _ z
  have hs := measurableSet_resolvedReading p R hR (fun z => (z 0:ℝ)) ρ
  have hind (h : Coeff n) (u : ℝ) : M (update h p u)=M h := by
    apply congrArg m
    funext i
    change update h p u i.val=h i.val
    exact update_of_ne (show i.val≠p from i.property) u h
  have hh := resolved_reading_probability p R hR (candidates_fixed p M hind _ _ _ _) (fun z => (z 0:ℝ)) hρ
  exact ((BlockDilations.prefix_measure n).measureReal_preimage hs.nullMeasurableSet).le.trans hh

/-- At every late date, even a table given only up to translation and
with erased labels forces all rational reconstructions into one short
field interval. The deleted labels may change in the reconstruction. -/
theorem late_reading_resolves (A : ℝ) (hA : 0≤A) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K := n+2
      let D := (2:ℝ)^K
      let h := (pathPauliDisorderShell ω n).ofLp
      ∀ (v : Fin K) (m : (Visible v→ℝ)→(Fin K→Bool)→ℝ) (t a T : ℝ), 0<T → T≤t →
        ∀ S : Finset (Fin K→Bool), (S.card:ℝ)≤D/(2*(K:ℝ)^17) →
          (∀ i∉S, |t*energy h i-m (visibleFields v h) i-a|≤A) →
          ∃ j, h∈cellReading v m A (8*(4*(A+1)+1)*(K:ℝ)^17/T) j := by
  filter_upwards [gaussian_template_diameter,regular_shells] with ω ht hv
  filter_upwards [ht,hv,eventually_ge_atTop 13] with n hn hnorm hn₀
  intro K D h v m t a T hT htt S hS hfit
  let q : PathLabel n := .inl (v,2)
  let M := m ∘ visibleFields v
  have hK : 0<(K:ℝ) := by dsimp only [K]; positivity
  have hlarge : (13:ℝ)≤K := by exact_mod_cast (show 13≤K by dsimp only [K]; omega)
  have hu := PiLp.norm_apply_le (pathPauliDisorderShell ω n) q
  have hb : ‖pathPauliDisorderShell ω n‖≤(K:ℝ) := by
    have hh : ‖pathPauliDisorderShell ω n‖^2≤13*(K:ℝ) := hnorm.2
    nlinarith only [hh,mul_le_mul_of_nonneg_right hlarge hK.le,hK,norm_nonneg (pathPauliDisorderShell ω n)]
  obtain ⟨j,hj⟩ := field_cell (Nat.cast_pos.mp hK) ((show |h q|≤‖pathPauliDisorderShell ω n‖ from hu).trans hb)
  refine ⟨j,exists_candidate q M h t a _ _ A _ S hS hj hfit,?_⟩
  intro z hz
  let y := (z 0:ℝ)
  let d := y-h q
  have he : shift h q d=update h q y := by rw [shift,show h q+d=y by dsimp only [d]; ring]
  obtain ⟨hy,V,hV,hfits⟩ := hz
  have hd : |d|≤1/(K:ℝ)^16 := by
    have ht := abs_sub_le y (cellCenter K j) (h q)
    rw [abs_sub_comm (cellCenter K j)] at ht
    change |y-cellCenter K j|<1/(2*(K:ℝ)^16) at hy
    calc
      _ ≤ 1/(2*(K:ℝ)^16)+1/(2*(K:ℝ)^16) := ht.trans (add_le_add hy.le hj.le)
      _ = _ := by ring
  have hmove := hn v d hd (M h) t (z 1:ℝ) a (z 2:ℝ) (A+1) S V hS hV (by positivity)
    (fun i hi => (hfit i hi).trans (le_add_of_nonneg_right zero_le_one)) (fun i hi => by
      rw [show shift h (.inl (v,2)) d=update h q y from he]
      exact (hfits i hi).le)
  rw [abs_mul,abs_of_pos (hT.trans_le htt)] at hmove
  change |h q-y|≤_
  rw [abs_sub_comm,le_div_iff₀ hT]
  exact (mul_le_mul_of_nonneg_left htt (abs_nonneg d)).trans hmove

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
