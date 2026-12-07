import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.Moments.SeparatedSlopes.Schedule
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.Moments.SeparatedSlopes.OctaveGrid

/-! # Every date of an octave and the gradients of the first energy levels

A grid of dates of spacing η covers the octave [T/2,T] once the operator
norm of the Hamiltonian is capped. The gate floor then holds at every
date of the octave outside an explicitly bounded event. -/

open MeasureTheory Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge
noncomputable section
local instance : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance

/-- Scheduled dates in one octave at a common budget and error. Uniform
weights on the first r levels have replica diagonal at most q!/r^q, and
every date sees the perturbation at resolution at least L/2. -/
theorem collision_edge_octave_schedule {ι : Type*} [Fintype ι] (n r : ℕ)
    (hr : r ≤ Fintype.card (Fin (n+2) → Bool)) (hr₀ : 0<r) {T L ρ δ c : ℝ}
    (hT : 0<T) (hL : |L| ≤ T) (hρ : 0<ρ) (hδ : 0 ≤ δ) (hc : 0 ≤ c) (q s : ℕ) (ε : ℝ) (t : ι → ℝ)
    (ht : ∀ i, T/2 ≤ |t i| ∧ |t i| ≤ T) (hε : ε+ρ<3/4) :
    let R := firstRanks (Fin (n+2) → Bool) r hr
    let v (h : Coeff n) (l : PathLabel n) (i : R) :=
      FirstGate.ResponseWeights.localMean (WithLp.toLp 2 h) l i.val
    pathPauliDisorderLaw.real ((fun ω l => pathPauliDisorderShell ω n l) ⁻¹'
      (⋃ i, BlockDilations.affordableDraw n s ε (t i))) ≤
      (fieldLaw n).real {h | c<nearCollisionWeight (fun _ : R => (r:ℝ)⁻¹) (v h) q δ} +
        (Fintype.card ι:ℝ)*(atMostQuarterCircuitEntropyBound (n+2) s*
          ((q.factorial:ℝ)/(r:ℝ)^q+c+Real.exp (-(L^2*δ)/8))/(1-(ε+ρ+1/4))^(2*q)) +
        4*Fintype.card (PathLabel n)*(r:ℝ)*L^2/(T*ρ) := by
  classical
  intro R v
  have h := collision_edge_schedule n r hr hr₀ δ hT hL hρ hc q (fun _ : ι => s) (fun _ => ε) t
    (fun i => (ht i).2) (fun _ => hε)
  refine h.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  have hτ : 0<1-(ε+ρ+1/4) := by linarith only [hε]
  have hcard : Fintype.card R=r := by rw [Fintype.card_coe,firstRanks_card]
  have hfloor : fidelityReplicaPermutationFloor (fun _ : R => (r:ℝ)⁻¹) q ≤ (q.factorial:ℝ)/(r:ℝ)^q := by
    have h' := uniform_permutation_floor (I:=R) (by rw [hcard]; exact hr₀) q
    rwa [hcard] at h'
  have hN : 0 ≤ atMostQuarterCircuitEntropyBound (n+2) s := by
    unfold atMostQuarterCircuitEntropyBound
    exact sum_nonneg fun k _ => by positivity
  have hexp (i : ι) : Real.exp (-((t i*(L/T))^2*δ)/2) ≤ Real.exp (-(L^2*δ)/8) := by
    apply Real.exp_le_exp.mpr
    have hsq : (T/2)^2 ≤ (t i)^2 := by
      have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ T/2) (ht i).1 2
      rwa [sq_abs] at h₂
    have he : (t i*(L/T))^2=(t i)^2*L^2/T^2 := by field_simp
    have h₁ : L^2/4 ≤ (t i*(L/T))^2 := by
      rw [he,le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg L)]
    linarith only [mul_le_mul_of_nonneg_right h₁ hδ]
  dsimp only
  calc
    _ ≤ ∑ _i : ι, atMostQuarterCircuitEntropyBound (n+2) s*
        ((q.factorial:ℝ)/(r:ℝ)^q+c+Real.exp (-(L^2*δ)/8))/(1-(ε+ρ+1/4))^(2*q) :=
      sum_le_sum fun i _ => div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hfloor le_rfl) (hexp i)) hN)
        (pow_pos hτ _).le
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

/-- Every date of the octave [T/2,T]. The grid has spacing η, and a cap B
on the operator norm turns a fit at any date into a fit at a grid date
with error larger by Bη. -/
theorem collision_edge_octave (n r : ℕ) (hr : r ≤ Fintype.card (Fin (n+2) → Bool)) (hr₀ : 0<r)
    {T L ρ δ η B c : ℝ} (hT : 0<T) (hL : |L| ≤ T) (hρ : 0<ρ) (hδ : 0 ≤ δ) (hη : 0<η) (hB : 0 ≤ B)
    (hc : 0 ≤ c) (q s : ℕ) (ε : ℝ) (hε : ε+B*η+ρ<3/4) :
    let R := firstRanks (Fin (n+2) → Bool) r hr
    let v (h : Coeff n) (l : PathLabel n) (i : R) :=
      FirstGate.ResponseWeights.localMean (WithLp.toLp 2 h) l i.val
    pathPauliDisorderLaw.real {ω | ∃ t ∈ Set.Icc (T/2) T, HasProjectiveCircuitApproximation (n+2) ε s
        (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t)} ≤
      pathPauliDisorderLaw.real {ω | B<‖pathHamiltonian (pathPauliDisorderShell ω n)‖} +
        ((fieldLaw n).real {h | c<nearCollisionWeight (fun _ : R => (r:ℝ)⁻¹) (v h) q δ} +
          ((⌊T/(2*η)⌋₊:ℝ)+1)*(atMostQuarterCircuitEntropyBound (n+2) s*
            ((q.factorial:ℝ)/(r:ℝ)^q+c+Real.exp (-(L^2*δ)/8))/(1-(ε+B*η+ρ+1/4))^(2*q)) +
          4*Fintype.card (PathLabel n)*(r:ℝ)*L^2/(T*ρ)) := by
  intro R v
  have hs := collision_edge_octave_schedule n r hr hr₀ hT hL hρ hδ hc q s (ε+B*η)
    (octaveDate T η) (octaveDate_mem hT hη) hε
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hs
  exact (measureReal_mono (octave_fit_subset n s hη hB ε)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hs))

/-- Scheduled dates of an octave under separated gradients. -/
theorem separated_edge_octave_schedule {ι : Type*} [Fintype ι] (n r : ℕ)
    (hr : r ≤ Fintype.card (Fin (n+2) → Bool)) (hr₀ : 0<r) {T L ρ δ : ℝ}
    (hT : 0<T) (hL : |L| ≤ T) (hρ : 0<ρ) (hδ : 0 ≤ δ) (q s : ℕ) (ε : ℝ) (t : ι → ℝ)
    (ht : ∀ i, T/2 ≤ |t i| ∧ |t i| ≤ T) (hε : ε+ρ<3/4) :
    let R := firstRanks (Fin (n+2) → Bool) r hr
    let v (h : Coeff n) (l : PathLabel n) (i : R) :=
      FirstGate.ResponseWeights.localMean (WithLp.toLp 2 h) l i.val
    pathPauliDisorderLaw.real ((fun ω l => pathPauliDisorderShell ω n l) ⁻¹'
      (⋃ i, BlockDilations.affordableDraw n s ε (t i))) ≤
      (fieldLaw n).real {h | ¬slopeSeparated (v h) q δ} +
        (Fintype.card ι:ℝ)*(atMostQuarterCircuitEntropyBound (n+2) s*
          ((q.factorial:ℝ)/(r:ℝ)^q+Real.exp (-(L^2*δ)/8))/(1-(ε+ρ+1/4))^(2*q)) +
        4*Fintype.card (PathLabel n)*(r:ℝ)*L^2/(T*ρ) := by
  intro R v
  have h := collision_edge_octave_schedule n r hr hr₀ hT hL hρ hδ le_rfl q s ε t ht hε
  simp only [add_zero] at h
  refine h.trans (add_le_add (add_le_add (measureReal_mono ?_) le_rfl) le_rfl)
  intro h hh hsep
  rw [Set.mem_setOf_eq,nearCollisionWeight_of_separated _ hsep] at hh
  exact lt_irrefl _ hh

/-- Every date of the octave [T/2,T] under separated gradients. -/
theorem separated_edge_octave (n r : ℕ) (hr : r ≤ Fintype.card (Fin (n+2) → Bool)) (hr₀ : 0<r)
    {T L ρ δ η B : ℝ} (hT : 0<T) (hL : |L| ≤ T) (hρ : 0<ρ) (hδ : 0 ≤ δ) (hη : 0<η) (hB : 0 ≤ B)
    (q s : ℕ) (ε : ℝ) (hε : ε+B*η+ρ<3/4) :
    let R := firstRanks (Fin (n+2) → Bool) r hr
    let v (h : Coeff n) (l : PathLabel n) (i : R) :=
      FirstGate.ResponseWeights.localMean (WithLp.toLp 2 h) l i.val
    pathPauliDisorderLaw.real {ω | ∃ t ∈ Set.Icc (T/2) T, HasProjectiveCircuitApproximation (n+2) ε s
        (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t)} ≤
      pathPauliDisorderLaw.real {ω | B<‖pathHamiltonian (pathPauliDisorderShell ω n)‖} +
        ((fieldLaw n).real {h | ¬slopeSeparated (v h) q δ} +
          ((⌊T/(2*η)⌋₊:ℝ)+1)*(atMostQuarterCircuitEntropyBound (n+2) s*
            ((q.factorial:ℝ)/(r:ℝ)^q+Real.exp (-(L^2*δ)/8))/(1-(ε+B*η+ρ+1/4))^(2*q)) +
          4*Fintype.card (PathLabel n)*(r:ℝ)*L^2/(T*ρ)) := by
  intro R v
  have h := collision_edge_octave n r hr hr₀ hT hL hρ hδ hη hB le_rfl q s ε hε
  simp only [add_zero] at h
  refine h.trans (add_le_add le_rfl (add_le_add (add_le_add (measureReal_mono ?_) le_rfl) le_rfl))
  intro h hh hsep
  rw [Set.mem_setOf_eq,nearCollisionWeight_of_separated _ hsep] at hh
  exact lt_irrefl _ hh

#print axioms collision_edge_octave
#print axioms separated_edge_octave_schedule
#print axioms separated_edge_octave
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge
