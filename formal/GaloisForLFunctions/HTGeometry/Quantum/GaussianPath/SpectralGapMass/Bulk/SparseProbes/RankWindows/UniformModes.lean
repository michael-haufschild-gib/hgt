import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.IsolatedModes
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.IsolatedFields.GaussianWindow
import GaloisForLFunctions.HTGeometry.PathShellPatchTransport

/-! # Fourier decay of relative spectra on bounded physical time windows -/

open Matrix Finset Filter MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
noncomputable section
private abbrev Reg (n : ℕ) := Matrix (Fin n→Bool) (Fin n→Bool) ℂ

/-- Rescaling fields puts a chosen harmonic into a nonresonant cosine window. -/
private theorem rescale_site {n : ℕ} {u : PathShell n} {d δ : ℝ} (hd : 0<d)
    {i : Fin (n+2)} (hi : isolatedLongitudinalSite u (1/d) (δ/d) i) :
    isolatedLongitudinalSite (d • u) 1 δ i := by
  intro l hl
  have hp : longitudinalPacket univ 1 l=d*longitudinalPacket univ (1/d) l := by
    rcases l with ⟨j,a⟩|j
    · by_cases ha : a=2 <;> simp [longitudinalPacket,ha,hd.ne']
    · simp [longitudinalPacket]
  change |d*u l-longitudinalPacket univ 1 l|≤δ
  rw [hp,←mul_sub,abs_mul,abs_of_pos hd]
  have h := (le_div_iff₀ hd).mp (hi l hl)
  rwa [mul_comm]

private theorem rescale_date {n : ℕ} (u : PathShell n) {d : ℝ} (hd : 0<d) (t : ℝ) :
    unitaryEvolution (pathHamiltonian (d • u)) (t/d)=unitaryEvolution (pathHamiltonian u) t := by
  have h : pathHamiltonian (d • u)=d • pathHamiltonian u := (pathHamiltonianLM n).map_smul d u
  rw [h,unitaryEvolution,unitaryEvolution,smul_comm (-Complex.I) d,smul_smul,div_mul_cancel₀ _ hd.ne']

/-- The pth relative Fourier mode is uniformly small once Kt² is large.
The gates, their supports, and the observation date may all depend on the draw. -/
theorem gaussian_bounded_relative_mode (p : ℕ) (hp : 0<p) {T κ : ℝ} (hκ : 0<κ) :
    ∃ A c : ℝ, 0<A ∧ 0<c ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      ∀ t : ℝ, A≤(n+2:ℕ)*t^2 → |t|≤T → ∀ C : TwoQubitCircuit (n+2),
      (C.gateCount:ℝ)≤c*(n+2:ℕ) →
      ‖regTrace ((C.eval.valᴴ*unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t)^p)‖<κ := by
  obtain ⟨L,δ,hL,hδ,hsel⟩ := select_spin_count hκ
  let b := max T 1
  have hb : 0<b := zero_lt_one.trans_le (le_max_right ..)
  let d := (p:ℝ)*b
  have hp' : 0<(p:ℝ) := Nat.cast_pos.mpr hp
  have hd : 0<d := mul_pos hp' hb
  obtain ⟨a,ha,h⟩ := gaussian_path_eventual_isolated_sites (1/d) (δ/d) (div_pos hδ hd)
  refine ⟨2*L*b^2/a,a/4,by positivity,by positivity,?_⟩
  filter_upwards [h] with ω hw
  filter_upwards [hw] with n hn
  obtain ⟨S,hcard,hgood⟩ := hn
  intro t hlate htime C hsmall
  let u := pathPauliDisorderShell ω n
  let E := S \ C.touchedSites
  have hrem := card_sdiff_add_card_inter S C.touchedSites
  have hint := (card_le_card (inter_subset_right : S∩C.touchedSites ⊆ C.touchedSites)).trans C.card_touchedSites_le
  have hR : (a/2)*(n+2:ℕ)≤(E.card:ℝ) := by
    have he : (E.card:ℝ)+((S∩C.touchedSites).card:ℝ)=(S.card:ℝ) := by exact_mod_cast hrem
    have hc : ((S∩C.touchedSites).card:ℝ)≤2*(C.gateCount:ℝ) := by exact_mod_cast hint
    linarith only [he,hc,hcard,hsmall]
  have hmass : L≤(E.card:ℝ)*(t/b)^2 := by
    rw [div_pow,←mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hb)]
    have hh := (div_le_iff₀ ha).mp hlate
    nlinarith only [hh,mul_le_mul_of_nonneg_right hR (sq_nonneg t)]
  have ht : t≠0 := by intro he; simp [he] at hmass; linarith only [hL,hmass]
  have hsmallt : |t/b|≤1 := by
    rw [abs_div,abs_of_pos hb,div_le_one hb]
    exact htime.trans (le_max_left ..)
  obtain ⟨j,hj,hcos⟩ := hsel (t/b) (abs_pos.mpr (div_ne_zero ht hb.ne')) hsmallt E.card hmass
  obtain ⟨F,hF,hj'⟩ := exists_subset_card_eq hj
  have hsub i (hi : i∈F) := mem_sdiff.mp (hF hi : i∈S \ C.touchedSites)
  have hh := isolated_interleaved_power (d • u) F C hδ.le
    (fun i hi => rescale_site hd (hgood i (hsub i hi).1))
    (disjoint_left.mpr (fun i hi => (hsub i hi).2)) (t/d) p
  have he : (p:ℝ)*(t/d)=t/b := by dsimp only [d]; field_simp [hp'.ne',hb.ne']
  rw [rescale_date u hd,he,hj'] at hh
  exact hh.trans_lt hcos

#print axioms gaussian_bounded_relative_mode
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
