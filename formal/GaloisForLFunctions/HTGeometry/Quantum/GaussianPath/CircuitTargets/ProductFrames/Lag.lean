import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitTargets.ProductFrames.Price
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitTargets.ProductFrames.Transfer
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Exponential.Parameters

/-! # Removing free spin rotations by comparing visits

All tensor factors of one-site unitaries are free, even if
interleaved arbitrarily among the paid gates. Group times by the
ordinary circuit net. Two times in one cell differ by a date
at which the orbit is close to a single product rotation. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ProductFrames
noncomputable section
open SpanningDensity.ProductInputs DiagonalSynthesis MeasureTheory
open SpectralJets.MomentResponse.FiniteDates
variable {K s d : ℕ}

theorem product_mul (U V : Fin K → Frame) :
    (basisUnitary (U*V)).val = (basisUnitary U).val * (basisUnitary V).val := by
  change _ = finiteLocalMatrix (fun i => (U i).val) * finiteLocalMatrix (fun i => (V i).val)
  rw [finiteLocalMatrix_mul]
  rfl

theorem product_inv (U : Fin K → Frame) :
    (basisUnitary U⁻¹).val = star (basisUnitary U).val := by
  change _ = star (finiteLocalMatrix (fun i => (U i).val))
  rw [Matrix.star_eq_conjTranspose,finiteLocalMatrix_conjTranspose]
  rfl

/-- Exact synthesis modulo phase and a free product at the output. -/
def Free (s : ℕ) (X : Register K) : Prop :=
  ∃ (U : Fin K → Frame) (Y : Register K), Realizes s Y ∧ X = (basisUnitary U).val*Y

theorem Free.product (U : Fin K → Frame) : Free 0 (basisUnitary U).val :=
  ⟨U,1,Realizes.one K,(mul_one _).symm⟩

theorem Free.paid {X : Register K} (h : Realizes s X) : Free s X := by
  refine ⟨1,X,h,?_⟩
  change X = finiteLocalMatrix (fun _ : Fin K => (1:Spin))*X
  rw [finiteLocalMatrix_one,one_mul]

/-- Local rotations can pass through a gate without changing its cost. -/
theorem Free.mul {X Y : Register K} {r : ℕ} (hx : Free s X) (hy : Free r Y) :
    Free (s+r) (X*Y) := by
  obtain ⟨U,A,ha,rfl⟩ := hx
  obtain ⟨V,B,hb,rfl⟩ := hy
  have hc : Realizes s ((basisUnitary V⁻¹).val*A*star (basisUnitary V⁻¹).val) :=
    AccuracyScales.TenthPlateau.realizes_conj_prodLocalMatrix (fun i => (V⁻¹ i).val)
      (fun i => Unitary.mem_iff.mp (V⁻¹ i).2) ha
  refine ⟨U*V,_,hc.mul hb,?_⟩
  rw [product_mul,product_inv,star_star]
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (basisUnitary V).val (star _),(Unitary.mem_iff.mp (basisUnitary V).2).2,
    Matrix.one_mul]

def visits (H : selfAdjoint (Register K)) (s : ℕ) (ε : ℝ) :=
  {t : ℝ | ∃ X, Free s X ∧ ‖unitaryEvolution H.val t - X‖ ≤ ε}

def cell (H : selfAdjoint (Register K)) (V : Basis K) :=
  {t : ℝ | ∃ (U : Fin K → Frame) (z : ℂ), ‖z‖=1 ∧
    ‖unitaryEvolution H.val t-z • ((basisUnitary U).val * V.val)‖ ≤ 11/100}

theorem cells_cover (H : selfAdjoint (Register K)) {G : Finset (Basis K)}
    (hg : covers G s) : visits H s (1/10) ⊆ ⋃ v : ↥G, cell H v.val := by
  rintro t ⟨X,⟨U,Y,⟨z,hz,C,hc,rfl⟩,rfl⟩,ht⟩
  obtain ⟨V,hV,h⟩ := hg C hc
  refine Set.mem_iUnion.mpr ⟨⟨V,hV⟩,U,z,hz,?_⟩
  rw [Matrix.mul_smul] at ht
  apply (norm_sub_le_norm_sub_add_norm_sub _ (z • ((basisUnitary U).val * C.eval.val)) _).trans
  refine (add_le_add ht ?_).trans (by norm_num : (1:ℝ)/10 + 1/100 ≤ 11/100)
  rw [←smul_sub,norm_smul,hz,one_mul,←Matrix.mul_sub,
    CStarRing.norm_mem_unitary_mul _ (basisUnitary U).2]
  exact h

/-- In a single cell, the two paid circuits cancel up to their net errors. -/
theorem cell_lag (H : selfAdjoint (Register K)) (V : Basis K) {t a : ℝ}
    (ht : t ∈ cell H V) (ha : a ∈ cell H V) :
    ∃ (U : Fin K → Frame) (c : ℂ), ‖c‖=1 ∧
      ‖unitaryEvolution H.val (t-a)-c • (basisUnitary U).val‖ ≤ 1/4 := by
  obtain ⟨U,z,hz,h⟩ := ht
  obtain ⟨W,w,hw,h'⟩ := ha
  let R := (basisUnitary (U*W⁻¹)).val
  let c := z*w⁻¹
  have hc : ‖c‖=1 := by rw [show c=z*w⁻¹ from rfl,norm_mul,norm_inv,hz,hw,inv_one,mul_one]
  have hR : R ∈ unitary (Register K) := (basisUnitary _).2
  have he : c • (R * (w • ((basisUnitary W).val*V.val))) =
      z • ((basisUnitary U).val*V.val) := by
    have hn : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
    unfold c R
    rw [Matrix.mul_smul,smul_smul,mul_assoc,inv_mul_cancel₀ hn,mul_one,product_mul,
      product_inv,Matrix.mul_assoc,←Matrix.mul_assoc (star _),(Unitary.mem_iff.mp (basisUnitary W).2).1,
      Matrix.one_mul]
  refine ⟨U*W⁻¹,c,hc,?_⟩
  change ‖unitaryEvolution H.val (t-a)-c • R‖ ≤ _
  rw [←CStarRing.norm_mul_mem_unitary _ (unitaryEvolution_mem_unitary H.2 a),Matrix.sub_mul,
    unitaryEvolution_sub_mul H,Matrix.smul_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (z • ((basisUnitary U).val * V.val)) _).trans
  refine (add_le_add h ?_).trans (by norm_num : (11:ℝ)/100+11/100 ≤ 1/4)
  rw [←he,←smul_sub,norm_smul,hc,one_mul,←Matrix.mul_sub,CStarRing.norm_mem_unitary_mul _ hR,
    norm_sub_rev]
  exact h'

private theorem small_mass {a : ℝ} (hK : 0 < K) (hl : 512 ≤ Nat.log 2 K)
    (hd : K < Nat.log 2 K*d) (ha : a ≤ 8*(K:ℝ)/logScale (Nat.log 2 K)^4) :
    (∀ s : ℕ, (s:ℝ) ≤ 2*a → s ≤ allowance K d) ∧
      2*(resolution K)^2*a ≤ 1/6400 := by
  let L := Nat.log 2 K
  let J := logScale L
  have hj : 512 ≤ J := by
    have hh : 512 ≤ (L:ℝ) := by exact_mod_cast hl
    dsimp only [J,logScale]
    linarith only [hh]
  have hp : 0 < J := by linarith only [hj]
  have hb : (65536:ℝ) ≤ J^2 := by nlinarith only [hj]
  have hc : (102400:ℝ) ≤ J^4 := by
    rw [show 4=2*2 by norm_num,pow_mul]
    nlinarith only [hb]
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  constructor
  · intro s hs
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    have hkd : (K:ℝ) ≤ J*d := by
      have h : (K:ℝ) ≤ (L:ℝ)*d := by exact_mod_cast hd.le
      exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))
    have he : (s:ℝ) * (4096*J) ≤ (d:ℝ) := by
      apply (mul_le_mul_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_left ha (by norm_num)))
        (by positivity : 0 ≤ (4096:ℝ)*J)).trans
      change 2*(8*(K:ℝ)/J^4)*(4096*J) ≤ _
      field_simp
      linarith only [mul_le_mul_of_nonneg_left hkd (by norm_num : (0:ℝ)≤65536),
        mul_le_mul_of_nonneg_right hb (mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) d))]
    dsimp only [J,logScale,L] at he
    exact_mod_cast he
  · have he : resolution K^2 = (K:ℝ)⁻¹ := by rw [resolution,inv_pow,Real.sq_sqrt hk.le]
    rw [he]
    apply (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*(K:ℝ)⁻¹)).trans
    change 2*(K:ℝ)⁻¹ * (8*K/J^4) ≤ _
    field_simp
    linarith only [hc]

open Filter SpectralJets.MomentResponse.Exponential

/-- A date chosen inside any net cell can be used as a common
origin for that cell. The scale is uniform over spectral sections. -/
theorem gaussian_lags :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K := n+2
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω n),
        isSelfAdjoint_pathHamiltonian _⟩
      ∀ d ≥ depth K, ∀ (V : Basis K) (a : ℝ), a ∈ cell H V →
        ∀ t ∈ cell H V, t-a ∈ compressed H (allowance K d) := by
  filter_upwards [gaussian_rotations] with ω hw
  filter_upwards [hw,(tendsto_add_atTop_nat 2).eventually
    (binary_tendsto.eventually (eventually_ge_atTop 512))] with n hn hl K H d hd V a ha t ht
  have hK : 2 ≤ K := by unfold K; omega
  have hL : 512 ≤ Nat.log 2 K := hl
  have hkd : K < Nat.log 2 K*d :=
    (Nat.lt_mul_div_succ K (by omega : 0 < Nat.log 2 K)).trans_le (Nat.mul_le_mul_left _ hd)
  obtain ⟨U,z,hz,h⟩ := cell_lag H V ht ha
  have hm : mass (resolution K) U ≤ 8*(K:ℝ)/logScale (Nat.log 2 K)^4 := by
    have h' := hn U (t-a) z hz (1/2) (by norm_num) (by norm_num)
      ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num))
    change 1/2 * mass (resolution K) U ≤ 4*(K:ℝ)/logScale (Nat.log 2 K)^4 at h'
    rw [mul_div_assoc (4:ℝ)] at h'
    rw [mul_div_assoc (8:ℝ)]
    linarith only [h']
  have hα : 0 < resolution K := by unfold resolution; positivity
  obtain ⟨hc,hp⟩ := small_mass (by omega) hL hkd hm
  let w := z * ∏ i, center (U i)
  have hw' : ‖w‖=1 := by simp [w,hz,norm_prod,center_norm]
  rw [adjusted_product U,smul_smul] at h
  exact ⟨_,w,_,_,hw',hα,compress_product hK hα U,hc,hp,h⟩

#print axioms Free.mul
#print axioms cell_lag
#print axioms gaussian_lags

end
end GaloisForLFunctions.HTGeometry.ProductFrames
