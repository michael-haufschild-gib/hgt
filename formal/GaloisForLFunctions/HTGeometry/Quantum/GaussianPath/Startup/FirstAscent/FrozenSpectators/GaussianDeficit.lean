import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.Deficit
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.AntipodalError.Deletion
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.ShortCircuitReplay.GateTranslation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPathCoefficientMass
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.ThermodynamicEdges.BlockWidths
import GaloisForLFunctions.HTGeometry.Quantum.PhysicalCircuitInversion.BudgetDistance

/-! # Maximal startup error at positive physical gate density -/

open Real Matrix MeasureTheory Filter Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators
open AntipodalError ShortCircuitReplay ThermodynamicEdges
open private phase_mem from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.AntipodalError.Deletion
open private subset_sq from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.ShortCircuitReplay.GateTranslation
noncomputable section

private theorem lost_mass {n : ℕ} (u : PathShell n) (R : Finset (Fin (n+2))) :
    (∑ i∈R, |u (.inl (i,2))|)^2≤(R.card:ℝ)*‖u‖^2 := by
  let e : Fin (n+2) ↪ PathLabel n := ⟨fun i => .inl (i,2),fun i j h => by simpa using h⟩
  simpa only [sum_map,card_map,e,Function.Embedding.coeFn_mk] using subset_sq u (R.map e)

/-- On almost every Gaussian chain, throughout the full-turn startup
band, any circuit on a sufficiently small fixed density of gates has
squared distance deficit O(Kt²). In particular its error approaches
two when |t|√K tends to zero after the first full turn. -/
theorem gaussian_extensive_deficit :
    ∃ c>0, ∃ A>0, ∃ C>0, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let H := shellOperator (pathPauliDisorderShell ω n)
      ∀ (t : ℝ) (s : ℕ), A≤K*|t| → (s:ℝ)≤c*K →
        4-(orbitCircuitDistance H s t)^2≤C*K*t^2 := by
  obtain ⟨a,b,ha,hb,hbulk⟩ := gaussian_path_eventual_coefficient_mass
  let c := a^2/(344*b)
  let A := 2*π/a
  let C := (sqrt 21+42)^2*b
  have hc : 0<c := by dsimp only [c]; positivity
  have hA : 0<A := div_pos two_pi_pos ha
  refine ⟨c,hc,A,hA,C,by dsimp only [C]; positivity,?_⟩
  filter_upwards [hbulk] with ω hω
  filter_upwards [hω] with n hn
  intro K H t s hdate hcost
  let u := pathPauliDisorderShell ω n
  let U := unitaryEvolution (pathHamiltonian u) |t|
  have hK : 0<K := Nat.cast_pos.mpr (by omega)
  have ht : 0 < |t| := pos_of_mul_pos_right (hA.trans_le hdate) hK.le
  have hdist : orbitCircuitDistance H s |t|=orbitCircuitDistance H s t := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,orbitCircuitDistance_neg_time]
  obtain ⟨z,hz,Q,hQ,he⟩ := (hasProjectiveCircuitApproximation_iff_infDist U s
    (orbitCircuitDistance H s |t|)).mpr le_rfl
  let Y := z • Q.eval.val
  have hY : Y∈unitary _ := phase_mem Q.eval.2 hz
  obtain ⟨R,hR,hr⟩ := supported_deficit u Q.touchedSites ht Y (Q.isSiteSupported_touchedSites.complex_smul z) hY
  have hnat : R.card≤86*s :=
    hR.trans ((Nat.mul_le_mul_left 43 (Q.card_touchedSites_le.trans (Nat.mul_le_mul_left 2 hQ))).trans_eq (by omega))
  have hcard : (R.card:ℝ)≤86*(c*K) := (Nat.cast_le.mpr hnat).trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left hcost (by norm_num))
  have hmass : ∑ i∈R, |u (.inl (i,2))|≤a*K/2 := by
    apply (sq_le_sq₀ (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).mp
    apply (lost_mass u R).trans
    calc
      _ ≤ (86*(c*K))*(b*K) := mul_le_mul hcard hn.2 (sq_nonneg _) (by positivity)
      _ = _ := by dsimp only [c]; field_simp [hb.ne']; ring
  have hall : (∑ i∈R, |u (.inl (i,2))|)+(∑ i∈Rᶜ, |u (.inl (i,2))|)=∑ i, |u (.inl (i,2))| :=
    sum_add_sum_compl ..
  have hfree : a*K≤2*∑ i∈Rᶜ, |u (.inl (i,2))| := by linarith only [hmass,hall,hn.1]
  have hturn : 2*π ≤ |t| * (a*K) := by
    have h := (div_le_iff₀ ha).mp hdate
    linarith only [h]
  have hdef := hr (hturn.trans (mul_le_mul_of_nonneg_left hfree ht.le))
  have hcirc : 4-(orbitCircuitDistance H s |t|)^2≤(deficit U Y)^2 := calc
    _ ≤ 4-‖U-Y‖^2 := sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) he 2) _
    _ ≤ _ := by rw [deficit,sq_sqrt']; exact le_max_left _ _
  rw [hdist] at hcirc
  apply hcirc.trans ((pow_le_pow_left₀ (sqrt_nonneg _) hdef 2).trans _)
  rw [mul_pow,mul_pow,sq_abs]
  have hh := mul_le_mul_of_nonneg_left hn.2 (mul_nonneg (sq_nonneg (sqrt 21+42)) (sq_nonneg t))
  exact hh.trans_eq (by dsimp only [C]; ring)

#print axioms gaussian_extensive_deficit
end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators
