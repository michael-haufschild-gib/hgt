import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitTargets.ProductFrames.Readout
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitTargets.ProductFrames.Partial
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitTargets.ProductFrames.NetPrice

/-! # Occupation for targets admitting score compression

The score is chosen in the actual eigenbasis. The loss in the
selected columns allows a new exceptional set for each target.
Everything entering the final Fourier bound is from a fixed net. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ProductFrames
noncomputable section
open DiagonalSynthesis MeasureTheory SpectralJets.MomentResponse.FiniteDates
variable {K d s : ℕ}

/-- Tests use the same physical propagator, but can have a different
scale and a different approximating unitary at each time. -/
def compressed (H : selfAdjoint (Register K)) (s : ℕ) := {t : ℝ |
  ∃ (X : Register K) (z : ℂ) (α a : ℝ), ‖z‖=1 ∧ 0 < α ∧ Compresses α X a ∧
    (∀ r : ℕ, (r:ℝ) ≤ 2*a → r ≤ s) ∧ 2*α^2*a ≤ 1/6400 ∧ ‖unitaryEvolution H.val t-z • X‖ ≤ 1/4}

private theorem entry_error (B : Basis K) {Y Z : Register K} (z c : ℂ) {ε : ℝ}
    (h : ‖z • Y - c • Z‖ ≤ ε) (j : Label K) :
    ‖z * coordinates B Y j j-c * coordinates B Z j j‖ ≤ ε := by
  have hh := (norm_entry_le_l2_opNorm (coordinates B (z • Y-c • Z)) j j).trans
    ((coordinates_norm B _).le.trans h)
  simpa only [coordinates,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] using hh

private theorem time_error (H : selfAdjoint (Register K)) (t : ℝ) {X : Register K}
    (z : ℂ) (h : ‖unitaryEvolution H.val t-z • X‖ ≤ 1/4) (j : Label K) :
    let B := H.2.isHermitian.eigenvectorUnitary
    ‖turn (H.2.isHermitian.eigenvalues j) t - z*coordinates B X j j‖ ≤ 1/4 := by
  intro B
  let f (j) := turn (H.2.isHermitian.eigenvalues j) t
  have hc : coordinates B (unitaryEvolution H.val t) = diagonal f := by
    have he : unitaryEvolution H.val t = B.val * diagonal f * star B.val :=
      unitaryEvolution_spectral H.2.isHermitian t
    rw [coordinates,he,←Matrix.mul_assoc,←Matrix.mul_assoc,(Unitary.mem_iff.mp B.2).1,
      Matrix.one_mul,Matrix.mul_assoc,(Unitary.mem_iff.mp B.2).1,Matrix.mul_one]
  have hh := entry_error (Y:=unitaryEvolution H.val t) (Z:=X) B 1 z (by rwa [one_smul] :
    ‖(1:ℂ) • unitaryEvolution H.val t - z • X‖ ≤ 1/4) j
  rw [hc,Matrix.diagonal_apply_eq,one_mul] at hh
  exact hh

def covers (G : Finset (Basis K)) (s : ℕ) := ∀ C : TwoQubitCircuit K, C.gateCount ≤ s →
    ∃ V ∈ G, ‖(C.eval : Register K)-V.val‖ ≤ 1/100

def phases (F : Finset ℂ) := ∀ z : ℂ, ‖z‖=1 → ∃ c ∈ F, ‖z-c‖ ≤ 1/80

private theorem net_point {F : Finset ℂ} {G : Finset (Basis K)} (hf : phases F)
    (hg : covers G s) {r : ℕ} (hr : r ≤ s) {W : Register K} (hw : Realizes r W)
    {z : ℂ} (hz : ‖z‖=1) :
    ∃ c ∈ F, ∃ V ∈ G, ‖z • W-c • V.val‖ ≤ 1/100+1/80 := by
  obtain ⟨a,ha,C,hc,rfl⟩ := hw
  obtain ⟨V,hV,h⟩ := hg C (hc.trans hr)
  have hza : ‖z*a‖ = 1 := by rw [norm_mul,hz,ha,one_mul]
  obtain ⟨c,hm,hf'⟩ := hf _ hza
  refine ⟨c,hm,V,hV,?_⟩
  rw [smul_smul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((z*a) • V.val) _).trans
  rw [←smul_sub,←sub_smul,norm_smul,norm_smul,hza,CStarRing.norm_of_mem_unitary V.2,
    one_mul,mul_one]
  exact add_le_add h hf'

def target (B : Basis K) (f : Fin d → Label K) (c : ℂ) (V : Basis K) :=
  fun j => c * coordinates B V.val (f j) (f j)

private theorem shifted_fit (e ω₀ t : ℝ) (x z : ℂ)
    (h : ‖turn e t-z*x‖ ≤ 1/4) :
    ‖turn (e-ω₀) t-(turn (-ω₀) t*z)*x‖ ≤ 1/4 := by
  have he : turn (e-ω₀) t = turn (-ω₀) t*turn e t := by
    unfold turn
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he,mul_assoc,←mul_sub,norm_mul,show ‖turn (-ω₀) t‖=1 by simp [turn,Complex.norm_exp],one_mul]
  exact h

theorem compressed_match (hd : 0 < d) (ω₀ : ℝ) (H : selfAdjoint (Register K))
    (f : Fin d → Label K) {F : Finset ℂ} {G : Finset (Basis K)} (hf : phases F) (hg : covers G s)
    {t : ℝ} (ht : t ∈ compressed H s) :
    ∃ c ∈ F, ∃ V ∈ G, t ∈ matchSet ((fun i => H.2.isHermitian.eigenvalues i - ω₀) ∘ f)
      (target H.2.isHermitian.eigenvectorUnitary f c V) := by
  obtain ⟨X,z,α,a,hz,hα,hx,ha,hb,hclose⟩ := ht
  let B := H.2.isHermitian.eigenvectorUnitary
  obtain ⟨r,W,hw,hc,hr,h⟩ := hx.read hα (score f B X) (score_bound hd f B hx.1)
    (score_full hd f B hx.1)
  let y := turn (-ω₀) t*z
  have hy : ‖y‖=1 := by simp [y,turn,Complex.norm_exp,hz]
  obtain ⟨c,hF,V,hG,hv⟩ := net_point hf hg (ha _ hr) hc hy
  obtain ⟨R,hR,he⟩ := few_failures hd f B hx.1 hw (h.trans hb)
  refine ⟨c,hF,V,hG,R,hR,?_⟩
  intro j hj
  let i := f j
  apply (norm_sub_le_norm_sub_add_norm_sub _ (y*coordinates B X i i) _).trans
  apply (add_le_add (shifted_fit _ ω₀ t _ _ (time_error H t z hclose i))
    (norm_sub_le_norm_sub_add_norm_sub _ (y*coordinates B W i i) _)).trans
  rw [←mul_sub,norm_mul,hy,one_mul]
  have h₁ : ‖coordinates B X i i-coordinates B W i i‖ ≤ 1/10 := he j hj
  change 1/4+(‖coordinates B X i i-coordinates B W i i‖+‖y*coordinates B W i i-c*coordinates B V.val i i‖) ≤ 2/5
  linarith only [h₁,entry_error B y c hv i]

def volumeFactor (d : ℕ) := (2:ℝ)^d * (3/(3:ℝ)^(d-d/8-d/16))

/-- The same fixed, finite circuit net serves all origins and all
score measurements, even for unbounded original word length. -/
theorem shifted_duration (hd : 3 ≤ d) (ω₀ : ℝ) (H : selfAdjoint (Register K))
    {δ : ℝ} (hδ : 0 < δ) (he : rich d (fun i => H.2.isHermitian.eigenvalues i - ω₀) δ)
    {F : Finset ℂ} {G : Finset (Basis K)} (hf : phases F) (hg : covers G s)
    (u T : ℝ) (ht : 0 < T) (hp : 2*((4:ℝ)^d)^2 ≤ T*δ) :
    volume.real (compressed H s ∩ Set.Icc u (u+T)) ≤
      ((F.card:ℝ)*(G.card:ℝ)) * (volumeFactor d*T) := by
  obtain ⟨S,f,hS,hs⟩ := he
  let B := H.2.isHermitian.eigenvectorUnitary
  let E := (fun i => H.2.isHermitian.eigenvalues i - ω₀) ∘ f
  let P := (↥F) × (↥G)
  let A (p : P) := matchSet E (target B f p.1.val p.2.val) ∩ Set.Icc u (u+T)
  have hsub : compressed H s ∩ Set.Icc u (u+T) ⊆ ⋃ p : P, A p := by
    rintro t ⟨h,h'⟩
    obtain ⟨c,hc,V,hV,hv⟩ := compressed_match (by omega) ω₀ H f hf hg h
    exact Set.mem_iUnion.mpr ⟨(⟨c,hc⟩,⟨V,hV⟩),hv,h'⟩
  have hfin : volume (⋃ p : P, A p) ≠ ⊤ :=
    measure_ne_top_of_subset (Set.iUnion_subset fun _ => Set.inter_subset_right) measure_Icc_lt_top.ne
  have ha (p : P) : volume.real (A p) ≤ volumeFactor d*T :=
    partial_duration hd E _ hS hδ hs ht hp u
  apply (measureReal_mono hsub hfin).trans ((measureReal_iUnion_fintype_le A).trans _)
  apply (sum_le_sum (fun p _ => ha p)).trans_eq
  simp only [sum_const,card_univ,P,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul,nsmul_eq_mul]

theorem compressed_duration (hd : 3 ≤ d) (H : selfAdjoint (Register K))
    {δ : ℝ} (hδ : 0 < δ) (he : rich d H.2.isHermitian.eigenvalues δ)
    {F : Finset ℂ} {G : Finset (Basis K)} (hf : phases F) (hg : covers G s)
    (u T : ℝ) (ht : 0 < T) (hp : 2*((4:ℝ)^d)^2 ≤ T*δ) :
    volume.real (compressed H s ∩ Set.Icc u (u+T)) ≤
      ((F.card:ℝ)*(G.card:ℝ)) * (volumeFactor d*T) :=
  shifted_duration hd 0 H hδ (by simpa only [sub_zero] using he) hf hg u T ht hp

#print axioms compressed_match
#print axioms compressed_duration

end
end GaloisForLFunctions.HTGeometry.ProductFrames
