import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.Moments.SeparatedSlopes.OctaveGrid
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.Moments.SeparatedSlopes.ExcitationGas

/-! # Every date of an octave from a gas of excitations among the first levels

The weights on the first r levels may depend on the base field. A bound
for the moment at half the field size then prices every date of an octave.
A gas of m excitations found among the first r levels gives the moment
(C(2q,q)/4^q + e^{-L²δ/8})^m at weight cap 2^{-m}. -/

open MeasureTheory Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge
noncomputable section
local instance : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance

/-- Scheduled dates of one octave. The base field passes when some weights
capped by W on the first r levels have order-q moment at most μ at field
size L/2; every date then sees a moment at most μ. -/
theorem moment_edge_schedule {ι : Type*} [Fintype ι] (n r : ℕ)
    (hr : r ≤ Fintype.card (Fin (n+2) → Bool)) {T L ρ W μ : ℝ}
    (hT : 0<T) (hL : |L| ≤ T) (hρ : 0<ρ) (hW : 0<W) (hμ : 0 ≤ μ) (q s : ℕ) (ε : ℝ) (t : ι → ℝ)
    (ht : ∀ i, T/2 ≤ |t i| ∧ |t i| ≤ T) (hε : ε+ρ<3/4) :
    let R := firstRanks (Fin (n+2) → Bool) r hr
    let v (h : Coeff n) (l : PathLabel n) (i : R) :=
      FirstGate.ResponseWeights.localMean (WithLp.toLp 2 h) l i.val
    pathPauliDisorderLaw.real ((fun ω l => pathPauliDisorderShell ω n l) ⁻¹'
      (⋃ i, BlockDilations.affordableDraw n s ε (t i))) ≤
      (fieldLaw n).real {h | ¬∃ w : R → ℝ, (∀ j, w j ∈ Set.Icc 0 W) ∧ ∑ j, w j=1 ∧
          slopeMoment w (v h) q (L/2) ≤ μ} +
        (Fintype.card ι:ℝ)*(atMostQuarterCircuitEntropyBound (n+2) s*μ/(1-(ε+ρ+1/4))^(2*q)) +
        4*Fintype.card (PathLabel n)*(r:ℝ)^2*W*L^2/(T*ρ) := by
  classical
  intro R v
  let N := atMostQuarterCircuitEntropyBound (n+2) s
  let τ := 1-(ε+ρ+1/4)
  have hτ : 0<τ := by dsimp only [τ]; linarith only [hε]
  have hN : 0 ≤ N := by
    dsimp only [N]
    unfold atMostQuarterCircuitEntropyBound
    exact sum_nonneg fun k _ => by positivity
  have hp : 0 ≤ N*μ/τ^(2*q) := div_nonneg (mul_nonneg hN hμ) (pow_pos hτ _).le
  have h := physical_schedule_twist_tail n r hr hT hL hρ hW (fun _ : ι => s) (fun _ => ε) t
    (fun _ => N*μ/τ^(2*q)) (fun i => (ht i).2) (fun _ => hε) (fun _ => hp)
  have hsum : (∑ _i : ι, N*μ/τ^(2*q))=(Fintype.card ι:ℝ)*(N*μ/τ^(2*q)) := by
    rw [sum_const,card_univ,nsmul_eq_mul]
  rw [hsum] at h
  refine h.trans (add_le_add (add_le_add (measureReal_mono ?_) le_rfl) le_rfl)
  intro h hh hex
  apply hh
  intro i
  obtain ⟨w,hw,hone,hm⟩ := hex
  refine ⟨q,w,hw,hone,?_⟩
  have hres : |L/2| ≤ |t i*(L/T)| := by
    rw [abs_mul,abs_div,abs_div,abs_two,abs_of_pos hT]
    have he : |t i| * (|L|/T)=|t i| * |L|/T := by ring
    rw [he,le_div_iff₀ hT]
    nlinarith only [mul_le_mul_of_nonneg_right (ht i).1 (abs_nonneg L)]
  calc
    _ ≤ N*slopeMoment w (v h) q (t i*(L/T)) :=
      affine_trace_price_le n s h R w (fun j => (hw j).1) q _ _ (t i)
    _ ≤ N*μ :=
      mul_le_mul_of_nonneg_left ((slopeMoment_anti (fun j => (hw j).1) (v h) q hres).trans hm) hN
    _ = τ^(2*q)*(N*μ/τ^(2*q)) := by field_simp [(pow_pos hτ (2*q)).ne']

/-- Every date of the octave [T/2,T], for weights chosen with the base field. -/
theorem moment_edge_octave (n r : ℕ) (hr : r ≤ Fintype.card (Fin (n+2) → Bool))
    {T L ρ W μ η B : ℝ} (hT : 0<T) (hL : |L| ≤ T) (hρ : 0<ρ) (hW : 0<W) (hμ : 0 ≤ μ) (hη : 0<η)
    (hB : 0 ≤ B) (q s : ℕ) (ε : ℝ) (hε : ε+B*η+ρ<3/4) :
    let R := firstRanks (Fin (n+2) → Bool) r hr
    let v (h : Coeff n) (l : PathLabel n) (i : R) :=
      FirstGate.ResponseWeights.localMean (WithLp.toLp 2 h) l i.val
    pathPauliDisorderLaw.real {ω | ∃ t ∈ Set.Icc (T/2) T, HasProjectiveCircuitApproximation (n+2) ε s
        (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t)} ≤
      pathPauliDisorderLaw.real {ω | B<‖pathHamiltonian (pathPauliDisorderShell ω n)‖} +
        ((fieldLaw n).real {h | ¬∃ w : R → ℝ, (∀ j, w j ∈ Set.Icc 0 W) ∧ ∑ j, w j=1 ∧
            slopeMoment w (v h) q (L/2) ≤ μ} +
          ((⌊T/(2*η)⌋₊:ℝ)+1)*(atMostQuarterCircuitEntropyBound (n+2) s*μ/
            (1-(ε+B*η+ρ+1/4))^(2*q)) +
          4*Fintype.card (PathLabel n)*(r:ℝ)^2*W*L^2/(T*ρ)) := by
  intro R v
  have hs := moment_edge_schedule n r hr hT hL hρ hW hμ q s (ε+B*η)
    (octaveDate T η) (octaveDate_mem hT hη) hε
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hs
  exact (measureReal_mono (octave_fit_subset n s hη hB ε)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hs))

/-- A gas of m excitations among the first r levels excludes s gates at
every date of the octave [T/2,T]. The exceptional event of the base field
is the absence of the gas; the reading error carries r²/2^m, so the gas
may occupy a small part of the first r levels. -/
theorem gas_edge_octave (n r m : ℕ) (hr : r ≤ Fintype.card (Fin (n+2) → Bool))
    {T L ρ δ η B : ℝ} (hT : 0<T) (hL : |L| ≤ T) (hρ : 0<ρ) (hη : 0<η) (hB : 0 ≤ B)
    (q s : ℕ) (ε : ℝ) (hε : ε+B*η+ρ<3/4) :
    let R := firstRanks (Fin (n+2) → Bool) r hr
    let v (h : Coeff n) (l : PathLabel n) (i : R) :=
      FirstGate.ResponseWeights.localMean (WithLp.toLp 2 h) l i.val
    pathPauliDisorderLaw.real {ω | ∃ t ∈ Set.Icc (T/2) T, HasProjectiveCircuitApproximation (n+2) ε s
        (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t)} ≤
      pathPauliDisorderLaw.real {ω | B<‖pathHamiltonian (pathPauliDisorderShell ω n)‖} +
        ((fieldLaw n).real {h | ¬gasLike (v h) m q δ} +
          ((⌊T/(2*η)⌋₊:ℝ)+1)*(atMostQuarterCircuitEntropyBound (n+2) s*
            (((2*q).choose q:ℝ)/4^q+Real.exp (-(L^2*δ)/8))^m/(1-(ε+B*η+ρ+1/4))^(2*q)) +
          4*Fintype.card (PathLabel n)*(r:ℝ)^2*(1/2:ℝ)^m*L^2/(T*ρ)) := by
  intro R v
  have hμ : 0 ≤ (((2*q).choose q:ℝ)/4^q+Real.exp (-(L^2*δ)/8))^m := by positivity
  have h := moment_edge_octave n r hr hT hL hρ (by positivity : (0:ℝ)<(1/2:ℝ)^m) hμ hη hB q s ε hε
  refine h.trans (add_le_add le_rfl (add_le_add (add_le_add (measureReal_mono ?_) le_rfl) le_rfl))
  intro h hh hgas
  apply hh
  obtain ⟨w,hw,hone,hm⟩ := gasLike_moment hgas (L/2)
  have he : -((L/2)^2*δ)/2=-(L^2*δ)/8 := by ring
  rw [he] at hm
  exact ⟨w,hw,hone,hm⟩

#print axioms moment_edge_octave
#print axioms gas_edge_octave
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge
