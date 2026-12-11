import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Collisions.BudgetLaw
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.GeodesicPacking
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.ResonantOccupation.OccupationLaw

/-! # Ordinary limiting gate fractions on spectral coincidences -/
open Filter MeasureTheory Set Topology
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions
noncomputable section
open SharpOccupation AdaptiveSampling ReturnExcursions.OriginalWait.PrecisionResponse
open private beatDates from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PrecisionResponse.CollisionDates
open private beats_eq_ticks from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Collisions.BeatClock
open private prefix_real from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.BoxLaw
open private tick_rate from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.PhysicalClock
open private measurable_visitSet from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.GeodesicPacking

private theorem beat_limit {K : ℕ} (H : selfAdjoint (Register K)) (g ε : ℝ) (s : ℕ) :
    ∃ p : ℝ, Tendsto (fun T : ℝ => (((beatDates g T).filter (fun t => t∈visitSet H s ε)).card:ℝ)/T) atTop (𝓝 p) := by
  by_cases hg : 0<g
  swap
  · exact ⟨0,by simp [beatDates,max_eq_left (le_of_not_gt hg)]⟩
  let τ := 1/g
  have hτ : 0<τ := one_div_pos.mpr hg
  let tick (n : ℕ) := τ+(n:ℝ)*τ
  let test (n : ℕ) := tick n∈visitSet H s ε
  have hdim : (2:ℕ)^K=(2^K-1)+1 := by
    have : 0<(2:ℕ)^K := by positivity
    omega
  let e := (qubitConfigFin K).trans (finCongr hdim)
  obtain ⟨p,hp⟩ := ResonantOccupation.physical_gate_frequency e H τ τ s ε
  have hfreq : Tendsto (fun n : ℕ => (countTicks test (n+1):ℝ)/(n+1)) atTop (𝓝 p) := by
    apply hp.congr
    intro n
    exact prefix_real tick (measurable_visitSet H s ε) n
  refine ⟨p/τ,(tick_rate test τ τ p hτ hfreq).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  have hinj : Function.Injective tick := by
    intro i j he
    exact_mod_cast mul_right_cancel₀ hτ.ne' (add_left_cancel he)
  rw [beats_eq_ticks g T hg hT,Finset.filter_image,Finset.card_image_of_injective _ hinj]

private theorem observed_limit {K : ℕ} [Nontrivial (Fin K→Bool)] (H : selfAdjoint (Register K))
    (hi : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) (s : ℕ) (ε : ℝ) :
    ∃ p : ℝ, Tendsto (budgetFraction H s ε) atTop (𝓝 p) := by
  let E := fun l => -H.2.isHermitian.eigenvalues l
  let w := fun i => E i/(2*Real.pi)
  have hmax := maximallyProjectiveEnergy_neg hi
  let I := Fin K→Bool
  choose p hp using fun l : I×I => beat_limit H (w l.1-w l.2) ε s
  have hsum := tendsto_finsetSum Finset.univ (fun l _ => hp l)
  have hc := hsum.div (collision_rate E hmax) (pair_rate_pos E hmax).ne'
  refine ⟨_,hc.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  have he := counted_once E hmax hT.le (fun t => t∈visitSet H s ε)
  simp only [Pi.div_apply]
  rw [←Finset.sum_div,←Nat.cast_sum,←he]
  exact div_div_div_cancel_right₀ hT.ne' _ _

private theorem root_pow (x : ℝ) {D : ℕ} (hD : 0<D) (hx : 0≤x) : (x^D)^((D:ℝ)⁻¹)=x := by
  rw [←Real.rpow_natCast,←Real.rpow_mul hx,mul_inv_cancel₀ (Nat.cast_pos.mpr hD).ne',Real.rpow_one]

/-- The ordinary time limit exists for each frozen prefix at every gate budget
and error. Its D-th root tends to the physical short-arc width at all
subcritical budgets on that same draw. -/
theorem gaussian_collision_root_limit :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∃ p : ℕ→ℕ→ℝ→ℝ,
      (∀ k s ε, let K := k+3
        let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
        Tendsto (budgetFraction H s ε) atTop (𝓝 (p k s ε))) ∧
      (∀ s : ℕ→ℕ, subcriticalBudget s → ∀ ε∈Ioo (0:ℝ) (Real.sqrt 2),
        Tendsto (fun k : ℕ => (p k (s (k+3)) ε)^(((2:ℝ)^(k+3))⁻¹)) atTop (𝓝 (physicalArc ε))) := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective,gaussian_collision_budget_exponent] with ω hs he
  let H (k : ℕ) : selfAdjoint (Register (k+3)) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
  choose p hp using fun k s ε => observed_limit (H k) (hs k) s ε
  refine ⟨p,hp,?_⟩
  intro s hsub ε hε
  let x := physicalArc ε
  have hx : 0<x := (physicalArc_spec hε.1 hε.2).1.1
  have hn (k j) : 0≤p k j ε := ge_of_tendsto' (hp k j ε) (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hrange {l b : ℝ} (hl : 0<l) (hlx : l<x) (hb : x<b) :
      ∀ᶠ k : ℕ in atTop, l≤(p k (s (k+3)) ε)^(((2:ℝ)^(k+3))⁻¹) ∧ (p k (s (k+3)) ε)^(((2:ℝ)^(k+3))⁻¹)≤b := by
    filter_upwards [he s hsub ε hε l b hl hlx hb] with k hk
    let D := (2:ℕ)^(k+3)
    have hD : 0<D := by dsimp only [D]; positivity
    have h := hp k (s (k+3)) ε
    have hlo : l^D≤p k (s (k+3)) ε := ge_of_tendsto h (hk.mono (fun _ ht => (ht _ le_rfl).1.le))
    have hup : p k (s (k+3)) ε≤b^D := le_of_tendsto h (hk.mono (fun _ ht => (ht _ le_rfl).2.le))
    have hcast : (D:ℝ)=(2:ℝ)^(k+3) := by simp [D]
    rw [←hcast,←root_pow l hD hl.le,←root_pow b hD (hx.trans hb).le]
    exact ⟨Real.rpow_le_rpow (pow_nonneg hl.le _) hlo (by positivity),
      Real.rpow_le_rpow (hn k _) hup (by positivity)⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨l,hl,hlx⟩ := exists_between (max_lt ha hx)
    exact (hrange ((le_max_right ..).trans_lt hl) hlx (lt_add_one x)).mono fun _ h => ((le_max_left ..).trans_lt hl).trans_le h.1
  · intro b hb
    obtain ⟨c,hc,hb'⟩ := exists_between hb
    exact (hrange (half_pos hx) (half_lt_self hx) hc).mono fun _ h => h.2.trans_lt hb'

#print axioms gaussian_collision_root_limit
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions
