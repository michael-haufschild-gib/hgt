import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadRecords.GapClusters
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.Repulsion.Dephasing
import GaloisForLFunctions.HTGeometry.ReplicaHilbertCoareaIncidenceLaw
import GaloisForLFunctions.HTGeometry.SelfAdjointPropagator

/-!
# Transport forces the onset of the spread plateau

Let Y be a probe on the first two sites and A = thicken R of them. If U(t) is within ε of a
unitary V of spread R, then U(t) Y U(t)^* is within 2ε‖Y‖ of V Y V^*, which is supported on A. So
two unit vectors ψ₁, ψ₂ with the same expectations for every operator supported on A see
expectations of U(t) Y U(t)^* that differ by at most 4ε‖Y‖.

Average over a record [a, a + T]. In the energy eigenbasis the record average of U(t) Y U(t)^*
is the pinched probe Y_diag plus the discrepancy of the dephasing estimate, so
⟨ψ|Y_diag|ψ⟩, the long-time average of ⟨ψ|U(t) Y U(t)^*|ψ⟩, is within
√(∑ |discrepancy|²) of the record average. On the Gaussian chain that square sum is at most
power(y) · cap/T, with cap = D² √N K², for every record (weighted level repulsion).

Hence: if the long-time averages of the probe in two states that agree on A differ by more
than 4ε‖Y‖ + 2√(power(y) cap/T), every record of length T contains a date with no fit of
spread R. The input is a transport property of the diagonal ensemble: the long-time average of
a local observable depends on the state outside A. No statistics of levels or gaps enter.
-/

open Finset Filter MeasureTheory Set Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadRecords
open SpreadPlateau Dephasing.PairedFields Dephasing.PairedFields.Repulsion
noncomputable section

variable {n : ℕ}

/-- The expectation of M in the vector ψ. -/
def vexp {I : Type*} [Fintype I] (ψ : I → ℂ) (M : Matrix I I ℂ) : ℂ := star ψ ⬝ᵥ (M *ᵥ ψ)

/-- Coordinates of ψ in the energy eigenbasis of the chain with couplings x. -/
def eigenCoords (x : Coeff n) (ψ : Index n → ℂ) : Index n → ℂ :=
  ((generator x).2.isHermitian.eigenvectorUnitary : MatPath n)ᴴ *ᵥ ψ

/-- The long-time average of the expectation of the evolved probe generator y in ψ: the
expectation of the probe pinched onto the energy eigenspaces. -/
def longAvg (x y : Coeff n) (ψ : Index n → ℂ) : ℂ :=
  ∑ i, ∑ j, star (eigenCoords x ψ i) *
    (if energies x i = energies x j then perturbation x y i j else 0) * eigenCoords x ψ j

private theorem vexp_sum {I : Type*} [Fintype I] (φ : I → ℂ) (M : Matrix I I ℂ) :
    vexp φ M = ∑ i, ∑ j, star (φ i) * M i j * φ j := by
  unfold vexp dotProduct mulVec
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply]
  ring

private theorem vexp_frame {I : Type*} [Fintype I] [DecidableEq I] {V : Matrix I I ℂ}
    (hV : V * Vᴴ = 1) (ψ : I → ℂ) (B : Matrix I I ℂ) :
    vexp ψ B = vexp (Vᴴ *ᵥ ψ) (Vᴴ * B * V) := by
  unfold vexp
  have h1 : (Vᴴ * B * V) *ᵥ (Vᴴ *ᵥ ψ) = Vᴴ *ᵥ (B *ᵥ ψ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hV, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
  rw [h1, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.conjTranspose_conjTranspose,
    Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]

private theorem norm_vexp_le {I : Type*} [Fintype I] [DecidableEq I] (ψ : I → ℂ)
    (M : Matrix I I ℂ) : ‖vexp ψ M‖ ≤ ‖M‖ * ‖WithLp.toLp 2 ψ‖^2 := by
  have he : vexp ψ M = inner ℂ (WithLp.toLp 2 ψ) (WithLp.toLp 2 (M *ᵥ ψ)) := by
    rw [inner_toLp_eq_finiteComplexInner]
    unfold vexp finiteComplexInner dotProduct
    simp only [Pi.star_apply, RCLike.star_def]
  rw [he]
  apply (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
  have hm := M.l2_opNorm_mulVec (WithLp.toLp 2 ψ)
  change ‖WithLp.toLp 2 (M *ᵥ ψ)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 ψ‖ at hm
  calc ‖WithLp.toLp 2 ψ‖ * ‖WithLp.toLp 2 (M *ᵥ ψ)‖
      ≤ ‖WithLp.toLp 2 ψ‖ * (‖M‖ * ‖WithLp.toLp 2 ψ‖) :=
        mul_le_mul_of_nonneg_left hm (norm_nonneg _)
    _ = ‖M‖ * ‖WithLp.toLp 2 ψ‖^2 := by ring

private theorem vexp_sub {I : Type*} [Fintype I] (ψ : I → ℂ) (M N : Matrix I I ℂ) :
    vexp ψ (M - N) = vexp ψ M - vexp ψ N := by
  unfold vexp
  rw [Matrix.sub_mulVec, dotProduct_sub]

/-- Conjugating a probe by two unitaries at distance d moves it by at most 2d‖Y‖. -/
private theorem norm_conj_sub_le {I : Type*} [Fintype I] [DecidableEq I] {U W : Matrix I I ℂ}
    (hu : ‖star U‖ = 1) (hw : ‖W‖ = 1) (Y : Matrix I I ℂ) :
    ‖U * Y * star U - W * Y * star W‖ ≤ 2 * ‖U - W‖ * ‖Y‖ := by
  have e : U * Y * star U - W * Y * star W = (U - W) * Y * star U + W * Y * star (U - W) := by
    rw [star_sub]
    noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(U - W) * Y * star U‖ ≤ ‖U - W‖ * ‖Y‖ := by
    refine (norm_mul_le _ _).trans ?_
    rw [hu, mul_one]
    exact norm_mul_le _ _
  have h2 : ‖W * Y * star (U - W)‖ ≤ ‖U - W‖ * ‖Y‖ := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_star]
    refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
    rw [hw, one_mul, mul_comm]
  linarith

/-- Cauchy–Schwarz for the double sum against a unit vector on both sides. -/
private theorem norm_double_le {I : Type*} [Fintype I] (φ : I → ℂ) (d : I → I → ℂ)
    (hφ : ∑ i, ‖φ i‖^2 = 1) :
    ‖∑ i, ∑ j, star (φ i) * d i j * φ j‖ ≤ √(∑ i, ∑ j, ‖d i j‖^2) := by
  have h1 : ‖∑ i, ∑ j, star (φ i) * d i j * φ j‖ ≤ ∑ i, ∑ j, (‖φ i‖ * ‖φ j‖) * ‖d i j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_mul, norm_star]
    exact le_of_eq (by ring)
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (I × I))
    (fun p => ‖φ p.1‖ * ‖φ p.2‖) (fun p => ‖d p.1 p.2‖)
  rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_product, Finset.sum_product] at h2
  have h3 : ∑ i, ∑ j, (‖φ i‖ * ‖φ j‖)^2 = 1 := by
    simp_rw [mul_pow]
    rw [← Finset.sum_mul_sum, hφ, one_mul]
  rw [h3, Real.sqrt_one, one_mul] at h2
  exact h1.trans h2

/-- The eigenbasis coordinates of a unit vector form a unit vector. -/
private theorem sum_norm_eigenCoords (x : Coeff n) (ψ : Index n → ℂ) (h : ‖WithLp.toLp 2 ψ‖ = 1) :
    ∑ i, ‖eigenCoords x ψ i‖^2 = 1 := by
  let V : MatPath n := ((generator x).2.isHermitian.eigenvectorUnitary : MatPath n)
  have hu : Vᴴ ∈ unitary (MatPath n) := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem (generator x).2.isHermitian.eigenvectorUnitary.2
  let Φ := Matrix.toEuclideanCLM (n := Index n) (𝕜 := ℂ)
  have hn : ‖WithLp.toLp 2 (eigenCoords x ψ)‖ = 1 := by
    rw [show WithLp.toLp 2 (eigenCoords x ψ) = (Φ Vᴴ) (WithLp.toLp 2 ψ) from
      (Matrix.toEuclideanCLM_toLp Vᴴ ψ).symm]
    exact (norm_apply_of_mem_unitary (Unitary.map_mem Φ hu) _).trans h
  have he := EuclideanSpace.norm_eq (WithLp.toLp 2 (eigenCoords x ψ))
  rw [hn] at he
  have hs : 0 ≤ ∑ i, ‖eigenCoords x ψ i‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 := congrArg (· ^ 2) he
  simp only [one_pow] at h1
  rw [Real.sq_sqrt (by simpa using hs)] at h1
  simpa using h1.symm

/-- The record average of the expectation of the evolved probe is its long-time average plus
the discrepancy of the dephasing estimate, paired with the eigenbasis coordinates. -/
private theorem integral_vexp (x y : Coeff n) (ψ : Index n → ℂ) (a T : ℝ) (hT : 0 < T) :
    (∫ t in a..a+T, vexp ψ (unitaryEvolution (generator x).val t * (generator y).val *
        star (unitaryEvolution (generator x).val t))) =
      (T:ℂ) * (∑ i, ∑ j, star (eigenCoords x ψ i) * discrepancy x y a T i j * eigenCoords x ψ j) +
        (T:ℂ) * longAvg x y ψ ∧
    Continuous fun t => vexp ψ (unitaryEvolution (generator x).val t * (generator y).val *
        star (unitaryEvolution (generator x).val t)) := by
  let V : MatPath n := ((generator x).2.isHermitian.eigenvectorUnitary : MatPath n)
  have hV : V * Vᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (generator x).2.isHermitian.eigenvectorUnitary.2
  let φ := eigenCoords x ψ
  have hform (t : ℝ) : vexp ψ (unitaryEvolution (generator x).val t * (generator y).val *
      star (unitaryEvolution (generator x).val t)) =
      ∑ i, ∑ j, star (φ i) * evolved x y t i j * φ j := by
    rw [vexp_frame hV, vexp_sum]
    rfl
  have hcev (i j : Index n) : Continuous fun t => evolved x y t i j := by
    have he : (fun t => evolved x y t i j) = fun t : ℝ => perturbation x y i j *
        Complex.exp (Complex.I * (((energies x j - energies x i : ℝ) : ℂ) * (t : ℂ))) :=
      funext fun t => motion x y i j t
    rw [he]
    fun_prop
  have hcf (i j : Index n) : Continuous fun t => star (φ i) * evolved x y t i j * φ j :=
    (continuous_const.mul (hcev i j)).mul continuous_const
  refine ⟨?_, ?_⟩
  · simp_rw [hform]
    rw [intervalIntegral.integral_finsetSum fun i _ =>
      (continuous_finsetSum _ fun j _ => hcf i j).intervalIntegrable _ _]
    simp_rw [intervalIntegral.integral_finsetSum fun j _ => (hcf _ j).intervalIntegrable _ _]
    have hT0 : (T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    have hterm (i j : Index n) : (∫ t in a..a+T, star (φ i) * evolved x y t i j * φ j) =
        (T:ℂ) * (star (φ i) * discrepancy x y a T i j * φ j) +
          (T:ℂ) * (star (φ i) * (if energies x i = energies x j then perturbation x y i j else 0) *
            φ j) := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
      have hr : (∫ t in a..a+T, evolved x y t i j) = remainder x y a T i j +
          if energies x i = energies x j then (T:ℂ)*perturbation x y i j else 0 := by
        unfold remainder
        ring
      have hd : remainder x y a T i j = (T:ℂ) * discrepancy x y a T i j := by
        unfold discrepancy
        field_simp
      rw [hr, hd]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  · simp_rw [hform]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hcf i j

/-- At a date with a fit of spread R, the expectations of the evolved probe in two vectors
that agree near the probe differ by at most 4ε‖Y‖. -/
private theorem fit_bound (x y : Coeff n) (R : ℕ) (ψ₁ ψ₂ : Index n → ℂ)
    (h₁ : ‖WithLp.toLp 2 ψ₁‖ = 1) (h₂ : ‖WithLp.toLp 2 ψ₂‖ = 1)
    (hloc : IsSiteSupported (SpreadMaximum.firstSites (n+2) 2) (generator y).val)
    (hsame : ∀ Z : MatPath n, IsSiteSupported (thicken R (SpreadMaximum.firstSites (n+2) 2)) Z →
      vexp ψ₁ Z = vexp ψ₂ Z)
    {ε t : ℝ} (hfit : t ∈ spreadVisitSet (generator x) R ε) :
    ‖vexp ψ₁ (unitaryEvolution (generator x).val t * (generator y).val *
        star (unitaryEvolution (generator x).val t)) -
      vexp ψ₂ (unitaryEvolution (generator x).val t * (generator y).val *
        star (unitaryEvolution (generator x).val t))‖ ≤ 4*ε*‖(generator y).val‖ := by
  set Y := (generator y).val with hY
  set X := unitaryEvolution (generator x).val t * Y * star (unitaryEvolution (generator x).val t)
  obtain ⟨c, hc, W, hWu, hsp, hfit⟩ := hfit
  have hU := unitaryEvolution_mem_unitary (generator x).2 t
  have hu : ‖star (unitaryEvolution (generator x).val t)‖ = 1 := by
    rw [norm_star]; exact CStarRing.norm_of_mem_unitary hU
  have hw : ‖c • W‖ = 1 := by rw [norm_smul, hc, CStarRing.norm_of_mem_unitary hWu, one_mul]
  have hd := norm_conj_sub_le hu hw Y
  have hcs : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  have hcc : (c • W) * Y * star (c • W) = W * Y * star W := by
    rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hcs, one_smul]
  rw [hcc] at hd
  have heq := hsame _ (hsp _ _ hloc)
  have hsplit : vexp ψ₁ X - vexp ψ₂ X =
      vexp ψ₁ (X - W*Y*star W) - vexp ψ₂ (X - W*Y*star W) := by
    rw [vexp_sub, vexp_sub, heq]
    ring
  have hb : ‖X - W*Y*star W‖ ≤ 2*ε*‖Y‖ :=
    hd.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have h1 := norm_vexp_le ψ₁ (X - W*Y*star W)
  have h2 := norm_vexp_le ψ₂ (X - W*Y*star W)
  rw [h₁, one_pow, mul_one] at h1
  rw [h₂, one_pow, mul_one] at h2
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- **Transport forces the onset of the spread plateau, for any couplings.** Let the probe
generator y be supported on the first two sites, and let ψ₁, ψ₂ be unit vectors with equal
expectations for every operator supported within R of them. If the long-time averages of the
probe in ψ₁ and ψ₂ differ by more than 4ε‖Y‖ + 2√(∑ |discrepancy|²), the record [a, a + T]
contains a date at which no unitary of spread R is within ε of the evolution. -/
theorem transport_onset (x y : Coeff n) (R : ℕ) (ψ₁ ψ₂ : Index n → ℂ)
    (h₁ : ‖WithLp.toLp 2 ψ₁‖ = 1) (h₂ : ‖WithLp.toLp 2 ψ₂‖ = 1)
    (hloc : IsSiteSupported (SpreadMaximum.firstSites (n+2) 2) (generator y).val)
    (hsame : ∀ Z : MatPath n, IsSiteSupported (thicken R (SpreadMaximum.firstSites (n+2) 2)) Z →
      vexp ψ₁ Z = vexp ψ₂ Z)
    {ε a T : ℝ} (hT : 0 < T)
    (hgap : 4*ε*‖(generator y).val‖ + 2*√(∑ i, ∑ j, ‖discrepancy x y a T i j‖^2) <
      ‖longAvg x y ψ₁ - longAvg x y ψ₂‖) :
    ∃ t ∈ Icc a (a+T), t ∉ spreadVisitSet (generator x) R ε := by
  by_contra hno
  push Not at hno
  set Y := (generator y).val with hY
  let X : ℝ → MatPath n := fun t => unitaryEvolution (generator x).val t * Y *
    star (unitaryEvolution (generator x).val t)
  have hpt : ∀ t ∈ Icc a (a+T), ‖vexp ψ₁ (X t) - vexp ψ₂ (X t)‖ ≤ 4*ε*‖Y‖ :=
    fun t ht => fit_bound x y R ψ₁ ψ₂ h₁ h₂ hloc hsame (hno t ht)
  obtain ⟨hi₁, hc₁⟩ := integral_vexp x y ψ₁ a T hT
  obtain ⟨hi₂, hc₂⟩ := integral_vexp x y ψ₂ a T hT
  set S := √(∑ i, ∑ j, ‖discrepancy x y a T i j‖^2)
  have hD₁ := norm_double_le (eigenCoords x ψ₁) (discrepancy x y a T)
    (sum_norm_eigenCoords x ψ₁ h₁)
  have hD₂ := norm_double_le (eigenCoords x ψ₂) (discrepancy x y a T)
    (sum_norm_eigenCoords x ψ₂ h₂)
  have hint : ‖∫ t in a..a+T, (vexp ψ₁ (X t) - vexp ψ₂ (X t))‖ ≤ 4*ε*‖Y‖ * |a+T-a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [Set.uIoc_of_le (by linarith)] at ht
      exact hpt t ⟨ht.1.le, ht.2⟩
  rw [intervalIntegral.integral_sub (hc₁.intervalIntegrable _ _) (hc₂.intervalIntegrable _ _),
    show a+T-a = T by ring, abs_of_pos hT] at hint
  change ‖(∫ t in a..a+T, vexp ψ₁ (unitaryEvolution (generator x).val t * (generator y).val *
      star (unitaryEvolution (generator x).val t))) - ∫ t in a..a+T, vexp ψ₂
      (unitaryEvolution (generator x).val t * (generator y).val *
      star (unitaryEvolution (generator x).val t))‖ ≤ _ at hint
  rw [hi₁, hi₂] at hint
  set D₁ := ∑ i, ∑ j, star (eigenCoords x ψ₁ i) * discrepancy x y a T i j * eigenCoords x ψ₁ j
  set D₂ := ∑ i, ∑ j, star (eigenCoords x ψ₂ i) * discrepancy x y a T i j * eigenCoords x ψ₂ j
  have hkey : longAvg x y ψ₁ - longAvg x y ψ₂ =
      ((T:ℂ) * D₁ + (T:ℂ) * longAvg x y ψ₁ - ((T:ℂ) * D₂ + (T:ℂ) * longAvg x y ψ₂)) / (T:ℂ) -
        (D₁ - D₂) := by
    have hT0 : (T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    field_simp
    ring
  have hfin : ‖longAvg x y ψ₁ - longAvg x y ψ₂‖ ≤ 4*ε*‖Y‖ + 2*S := by
    rw [hkey]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
    have h3 : ‖D₁ - D₂‖ ≤ 2*S := (norm_sub_le _ _).trans (by linarith)
    have h4 : ‖(T:ℂ) * D₁ + (T:ℂ) * longAvg x y ψ₁ - ((T:ℂ) * D₂ + (T:ℂ) * longAvg x y ψ₂)‖ / T ≤
        4*ε*‖Y‖ := by
      rw [div_le_iff₀ hT]
      exact hint
    linarith
  exact (lt_irrefl _ (hgap.trans_le hfin))

/-- **Transport onset on the Gaussian chain.** Almost surely, for all large chains, for every
probe on the first two sites, every R, every pair of unit vectors agreeing on all operators
supported within R of the probe, and every record [a, a + T]: if the long-time averages of the
probe in the two vectors differ by more than 4ε‖Y‖ + 2√(power(y) cap/T), then the record
contains a date with no fit of spread R at error ε. -/
theorem gaussian_transport_onset :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      ∀ (y : Coeff n) (R : ℕ) (ψ₁ ψ₂ : Index n → ℂ),
        ‖WithLp.toLp 2 ψ₁‖ = 1 → ‖WithLp.toLp 2 ψ₂‖ = 1 →
        IsSiteSupported (SpreadMaximum.firstSites (n+2) 2) (generator y).val →
        (∀ Z : MatPath n, IsSiteSupported (thicken R (SpreadMaximum.firstSites (n+2) 2)) Z →
          vexp ψ₁ Z = vexp ψ₂ Z) →
        ∀ ε a T : ℝ, 0 < T →
          4*ε*‖(generator y).val‖ + 2*√(power y * cap n / T) <
            ‖longAvg (draw n ω) y ψ₁ - longAvg (draw n ω) y ψ₂‖ →
          ∃ t ∈ Icc a (a+T), t ∉ spreadVisitSet (generator (draw n ω)) R ε := by
  filter_upwards [gaussian_dephasing] with ω hω
  filter_upwards [hω] with n hn
  intro y R ψ₁ ψ₂ h₁ h₂ hloc hsame ε a T hT hgap
  refine transport_onset (draw n ω) y R ψ₁ ψ₂ h₁ h₂ hloc hsame hT (lt_of_le_of_lt ?_ hgap)
  have hs := Real.sqrt_le_sqrt (hn y a T hT).1
  linarith

#print axioms gaussian_transport_onset

/-- The evolved probe has operator norm ‖Y‖, so the two expectations differ by at most 2‖Y‖. -/
private theorem diff_le_two (x y : Coeff n) (ψ₁ ψ₂ : Index n → ℂ)
    (h₁ : ‖WithLp.toLp 2 ψ₁‖ = 1) (h₂ : ‖WithLp.toLp 2 ψ₂‖ = 1) (t : ℝ) :
    ‖vexp ψ₁ (unitaryEvolution (generator x).val t * (generator y).val *
        star (unitaryEvolution (generator x).val t)) -
      vexp ψ₂ (unitaryEvolution (generator x).val t * (generator y).val *
        star (unitaryEvolution (generator x).val t))‖ ≤ 2*‖(generator y).val‖ := by
  have hU := unitaryEvolution_mem_unitary (generator x).2 t
  have hn : ‖unitaryEvolution (generator x).val t * (generator y).val *
      star (unitaryEvolution (generator x).val t)‖ ≤ ‖(generator y).val‖ := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_star, CStarRing.norm_of_mem_unitary hU, mul_one]
    refine (norm_mul_le _ _).trans ?_
    rw [CStarRing.norm_of_mem_unitary hU, one_mul]
  have h1 := norm_vexp_le ψ₁ (unitaryEvolution (generator x).val t * (generator y).val *
    star (unitaryEvolution (generator x).val t))
  have h2 := norm_vexp_le ψ₂ (unitaryEvolution (generator x).val t * (generator y).val *
    star (unitaryEvolution (generator x).val t))
  rw [h₁, one_pow, mul_one] at h1
  rw [h₂, one_pow, mul_one] at h2
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- **Transport gives a positive density of high spread on every record, for any couplings.**
Under the hypotheses of the onset theorem without the gap condition, the dates of [a, a + T] at
which the two expectations of the evolved probe differ by more than 4ε‖Y‖ have no fit of
spread R, and their measure is at least T (Δ - 4ε‖Y‖ - 2√(∑ |discrepancy|²))/(2‖Y‖), where Δ is
the difference of the long-time averages. -/
theorem transport_density (x y : Coeff n) (R : ℕ) (ψ₁ ψ₂ : Index n → ℂ)
    (h₁ : ‖WithLp.toLp 2 ψ₁‖ = 1) (h₂ : ‖WithLp.toLp 2 ψ₂‖ = 1)
    (hloc : IsSiteSupported (SpreadMaximum.firstSites (n+2) 2) (generator y).val)
    (hsame : ∀ Z : MatPath n, IsSiteSupported (thicken R (SpreadMaximum.firstSites (n+2) 2)) Z →
      vexp ψ₁ Z = vexp ψ₂ Z)
    {ε a T : ℝ} (hε : 0 ≤ ε) (hT : 0 < T) :
    let f : ℝ → ℂ := fun t => vexp ψ₁ (unitaryEvolution (generator x).val t * (generator y).val *
        star (unitaryEvolution (generator x).val t)) -
      vexp ψ₂ (unitaryEvolution (generator x).val t * (generator y).val *
        star (unitaryEvolution (generator x).val t))
    let B := Icc a (a+T) ∩ {t | 4*ε*‖(generator y).val‖ < ‖f t‖}
    B ⊆ Icc a (a+T) \ spreadVisitSet (generator x) R ε ∧
      T * (‖longAvg x y ψ₁ - longAvg x y ψ₂‖ - 4*ε*‖(generator y).val‖ -
        2*√(∑ i, ∑ j, ‖discrepancy x y a T i j‖^2)) ≤ 2*‖(generator y).val‖ * volume.real B := by
  intro f B
  set Y := (generator y).val with hY
  refine ⟨fun t ht => ⟨ht.1, fun hfit => (fit_bound x y R ψ₁ ψ₂ h₁ h₂ hloc hsame hfit).not_gt ht.2⟩, ?_⟩
  obtain ⟨hi₁, hc₁⟩ := integral_vexp x y ψ₁ a T hT
  obtain ⟨hi₂, hc₂⟩ := integral_vexp x y ψ₂ a T hT
  have hcf : Continuous f := hc₁.sub hc₂
  have hBm : MeasurableSet B :=
    measurableSet_Icc.inter (measurableSet_lt measurable_const hcf.norm.measurable)
  set S := √(∑ i, ∑ j, ‖discrepancy x y a T i j‖^2)
  have hD₁ := norm_double_le (eigenCoords x ψ₁) (discrepancy x y a T)
    (sum_norm_eigenCoords x ψ₁ h₁)
  have hD₂ := norm_double_le (eigenCoords x ψ₂) (discrepancy x y a T)
    (sum_norm_eigenCoords x ψ₂ h₂)
  -- pointwise majorant of the norm of f
  have hmaj (t : ℝ) (ht : t ∈ Icc a (a+T)) :
      ‖f t‖ ≤ 4*ε*‖Y‖ + 2*‖Y‖ * B.indicator (fun _ => (1:ℝ)) t := by
    by_cases hb : t ∈ B
    · rw [Set.indicator_of_mem hb, mul_one]
      have := diff_le_two x y ψ₁ ψ₂ h₁ h₂ t
      have hY0 : 0 ≤ ε*‖Y‖ := mul_nonneg hε (norm_nonneg _)
      linarith
    · rw [Set.indicator_of_notMem hb, mul_zero, add_zero]
      exact le_of_not_gt fun h => hb ⟨ht, h⟩
  have hint : ‖∫ t in a..a+T, f t‖ ≤ 4*ε*‖Y‖*T + 2*‖Y‖*volume.real B := by
    have hab : a ≤ a+T := by linarith
    have hind : IntervalIntegrable (fun t => B.indicator (fun _ => (1:ℝ)) t) volume a (a+T) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      have hone : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc a (a+T)) volume :=
        continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      exact hone.indicator hBm
    have hgi : IntervalIntegrable (fun t => 4*ε*‖Y‖ + 2*‖Y‖ * B.indicator (fun _ => (1:ℝ)) t)
        volume a (a+T) := intervalIntegrable_const.add (hind.const_mul _)
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    refine (intervalIntegral.integral_mono_on hab (hcf.norm.intervalIntegrable _ _) hgi hmaj).trans ?_
    rw [intervalIntegral.integral_add intervalIntegrable_const (hind.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hab, integral_indicator hBm, setIntegral_const, smul_eq_mul,
      smul_eq_mul, mul_one, measureReal_restrict_apply hBm, show a+T-a = T by ring]
    have hfin : volume B ≠ ⊤ :=
      measure_ne_top_of_subset inter_subset_left measure_Icc_lt_top.ne
    have hsub : volume.real (B ∩ Ioc a (a+T)) ≤ volume.real B :=
      measureReal_mono inter_subset_left hfin
    have := mul_le_mul_of_nonneg_left hsub (by positivity : (0:ℝ) ≤ 2*‖Y‖)
    linarith
  rw [intervalIntegral.integral_sub (hc₁.intervalIntegrable _ _) (hc₂.intervalIntegrable _ _),
    hi₁, hi₂] at hint
  set D₁ := ∑ i, ∑ j, star (eigenCoords x ψ₁ i) * discrepancy x y a T i j * eigenCoords x ψ₁ j
  set D₂ := ∑ i, ∑ j, star (eigenCoords x ψ₂ i) * discrepancy x y a T i j * eigenCoords x ψ₂ j
  have hkey : (T:ℂ) * (longAvg x y ψ₁ - longAvg x y ψ₂) =
      ((T:ℂ) * D₁ + (T:ℂ) * longAvg x y ψ₁ - ((T:ℂ) * D₂ + (T:ℂ) * longAvg x y ψ₂)) -
        (T:ℂ) * (D₁ - D₂) := by ring
  have hnorm := congrArg norm hkey
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT] at hnorm
  have h3 : ‖(T:ℂ) * (D₁ - D₂)‖ ≤ T * (2*S) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) hT.le
  have h4 := norm_sub_le ((T:ℂ) * D₁ + (T:ℂ) * longAvg x y ψ₁ - ((T:ℂ) * D₂ + (T:ℂ) * longAvg x y ψ₂))
    ((T:ℂ) * (D₁ - D₂))
  rw [← hnorm] at h4
  nlinarith

#print axioms transport_density

/-- **Positive density of high spread on the Gaussian chain.** Almost surely, for all large
chains, under the hypotheses of the transport onset, the dates of any record [a, a + T] without a
fit of spread R have measure at least T (Δ - 4ε‖Y‖ - 2√(power(y) cap/T))/(2‖Y‖), Δ the difference
of the long-time averages of the probe in the two vectors. -/
theorem gaussian_transport_density :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      ∀ (y : Coeff n) (R : ℕ) (ψ₁ ψ₂ : Index n → ℂ),
        ‖WithLp.toLp 2 ψ₁‖ = 1 → ‖WithLp.toLp 2 ψ₂‖ = 1 →
        IsSiteSupported (SpreadMaximum.firstSites (n+2) 2) (generator y).val →
        (∀ Z : MatPath n, IsSiteSupported (thicken R (SpreadMaximum.firstSites (n+2) 2)) Z →
          vexp ψ₁ Z = vexp ψ₂ Z) →
        ∀ ε a T : ℝ, 0 ≤ ε → 0 < T →
          ∃ B ⊆ Icc a (a+T) \ spreadVisitSet (generator (draw n ω)) R ε,
            T * (‖longAvg (draw n ω) y ψ₁ - longAvg (draw n ω) y ψ₂‖ -
              4*ε*‖(generator y).val‖ - 2*√(power y * cap n / T)) ≤
              2*‖(generator y).val‖ * volume.real B := by
  filter_upwards [gaussian_dephasing] with ω hω
  filter_upwards [hω] with n hn
  intro y R ψ₁ ψ₂ h₁ h₂ hloc hsame ε a T hε hT
  obtain ⟨hB, hvol⟩ := transport_density (draw n ω) y R ψ₁ ψ₂ h₁ h₂ hloc hsame (a := a) hε hT
  refine ⟨_, hB, le_trans ?_ hvol⟩
  have hs := Real.sqrt_le_sqrt (hn y a T hT).1
  exact mul_le_mul_of_nonneg_left (by linarith) hT.le

#print axioms gaussian_transport_density

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadRecords
