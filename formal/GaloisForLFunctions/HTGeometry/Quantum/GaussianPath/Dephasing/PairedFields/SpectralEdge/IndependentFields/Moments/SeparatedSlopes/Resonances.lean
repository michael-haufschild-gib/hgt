import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.Moments.SeparatedSlopes.GasOctave

/-! # Resonant levels cost their weight to the power 2q

The moment is the Gaussian mean of the 2q-th power of an amplitude that is
linear in the weights. Replacing the vectors of levels of total weight β
moves the amplitude by at most 2β, so the moment changes by a factor 4^q
and an additive (4β)^{2q}. A gas in which a fraction β of the levels fails
the gas form therefore still prices every date of an octave. -/

open Finset Real MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge
noncomputable section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

private abbrev law (J : Type*) [Fintype J] := Measure.pi fun _ : J => gaussianReal 0 1

/-- The amplitude of the identity twist under an independent field g. -/
private def amp (w : I → ℝ) (v : J → I → ℝ) (L : ℝ) (g : J → ℝ) : ℂ :=
  twistedFiniteSpectralAmplitude w (fieldEnergy v g) (fun _ => 1) L

omit [DecidableEq I] in
private theorem amp_continuous (w : I → ℝ) (v : J → I → ℝ) (L : ℝ) : Continuous (amp w v L) := by
  unfold amp twistedFiniteSpectralAmplitude fieldEnergy
  fun_prop

omit [DecidableEq I] in
private theorem norm_amp_le {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (v : J → I → ℝ) (L : ℝ) (g : J → ℝ) :
    ‖amp w v L g‖ ≤ ∑ i, w i := by
  unfold amp twistedFiniteSpectralAmplitude
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  simp only [norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,
    Real.norm_of_nonneg (hw i),mul_one,le_refl]

omit [DecidableEq I] in
private theorem amp_integrable {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (v : J → I → ℝ) (L : ℝ) (n : ℕ) :
    Integrable (fun g => ‖amp w v L g‖^n) (law J) := by
  apply Integrable.of_bound ((amp_continuous w v L).norm.pow n).aestronglyMeasurable ((∑ i, w i)^n)
  refine ae_of_all _ fun g => ?_
  change ‖‖amp w v L g‖^n‖ ≤ _
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) n)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_amp_le hw v L g) n

/-- The moment as the Gaussian mean of the 2q-th power of the amplitude. -/
private theorem slopeMoment_eq_norm_integral (w : I → ℝ) (v : J → I → ℝ) (q : ℕ) (L : ℝ) :
    slopeMoment w v q L=∫ g, ‖amp w v L g‖^(2*q) ∂law J := by
  have h := slopeMoment_eq_integral w v q L
  have hpt (g : J → ℝ) : twistedFiniteSpectralFidelity w (fieldEnergy v g) (fun _ => 1) L ^ q =
      ((‖amp w v L g‖^(2*q):ℝ):ℂ) := by
    unfold twistedFiniteSpectralFidelity amp
    rw [Complex.normSq_eq_norm_sq,pow_mul]
    push_cast
    rfl
  simp_rw [hpt] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-- Changing the vectors of levels of total weight at most β. -/
theorem slopeMoment_perturb {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (v v' : J → I → ℝ) (B : Finset I)
    {β : ℝ} (hB : ∑ i ∈ B, w i ≤ β) (hv : ∀ i ∉ B, ∀ l, v l i=v' l i) (q : ℕ) (L : ℝ) :
    slopeMoment w v q L ≤ (4^q*slopeMoment w v' q L+(4*β)^(2*q))/2 := by
  have hβ : 0 ≤ β := (sum_nonneg fun i _ => hw i).trans hB
  have hdiff (g : J → ℝ) : ‖amp w v L g‖ ≤ ‖amp w v' L g‖+2*β := by
    have hterm (i : I) : ‖(w i:ℂ)*1*Complex.exp (((fieldEnergy v g i*L:ℝ):ℂ)*Complex.I)-
        (w i:ℂ)*1*Complex.exp (((fieldEnergy v' g i*L:ℝ):ℂ)*Complex.I)‖ ≤
          if i ∈ B then 2*w i else 0 := by
      split_ifs with hi
      · apply (norm_sub_le _ _).trans_eq
        simp only [norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,
          Real.norm_of_nonneg (hw i),mul_one]
        ring
      · have he : fieldEnergy v g i=fieldEnergy v' g i := by
          unfold fieldEnergy
          exact sum_congr rfl fun l _ => by rw [hv i hi l]
        rw [he,sub_self,norm_zero]
    have hsub : ‖amp w v L g-amp w v' L g‖ ≤ 2*β := by
      unfold amp twistedFiniteSpectralAmplitude
      rw [←sum_sub_distrib]
      apply ((norm_sum_le _ _).trans (sum_le_sum fun i _ => hterm i)).trans
      rw [sum_ite_mem,univ_inter,←mul_sum]
      linarith only [hB]
    linarith only [norm_sub_norm_le (amp w v L g) (amp w v' L g),hsub]
  have hpt (g : J → ℝ) :
      ‖amp w v L g‖^(2*q) ≤ (4^q*‖amp w v' L g‖^(2*q)+(4*β)^(2*q))/2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hdiff g) (2*q)
    have h2 := (convexOn_pow (𝕜:=ℝ) (2*q)).2
      (Set.mem_Ici.mpr (mul_nonneg (by norm_num) (norm_nonneg (amp w v' L g)) : (0:ℝ) ≤ 2*‖amp w v' L g‖))
      (Set.mem_Ici.mpr (mul_nonneg (by norm_num) hβ : (0:ℝ) ≤ 4*β))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)+1/2=1)
    simp only [smul_eq_mul] at h2
    have h3 : (‖amp w v' L g‖+2*β)^(2*q)=(1/2*(2*‖amp w v' L g‖)+1/2*(4*β))^(2*q) := by
      congr 1
      ring
    have h4 : (2*‖amp w v' L g‖)^(2*q)=4^q*‖amp w v' L g‖^(2*q) := by
      rw [mul_pow,pow_mul]
      norm_num
    rw [h3] at h1
    rw [h4] at h2
    linarith only [h1,h2]
  rw [slopeMoment_eq_norm_integral,slopeMoment_eq_norm_integral]
  have hi' := amp_integrable hw v' L (2*q)
  calc
    (∫ g, ‖amp w v L g‖^(2*q) ∂law J) ≤
        ∫ g, (4^q*‖amp w v' L g‖^(2*q)+(4*β)^(2*q))/2 ∂law J :=
      integral_mono (amp_integrable hw v L (2*q))
        (((hi'.const_mul _).add (integrable_const _)).div_const 2) hpt
    _ = _ := by
      rw [integral_div,integral_add (hi'.const_mul _) (integrable_const _),integral_const_mul,
        integral_const]
      simp

/-- The gas form with exceptions: among the 2^m labelled levels a set of
at most β 2^m may have arbitrary vectors. -/
def gasLikeUpTo (v : J → I → ℝ) (m q : ℕ) (δ β : ℝ) : Prop :=
  ∃ (e : (Fin m → Bool) ↪ I) (f : Fin m ↪ J) (lam c : Fin m → ℝ) (B : Finset (Fin m → Bool)),
    (∀ a, 4*δ ≤ lam a^2) ∧ (B.card:ℝ) ≤ β*2^m ∧
      ∀ S ∉ B, ∀ a, |v (f a) (e S)-(c a+gasSlope lam a S)| ≤ |lam a|/(4*q)

/-- Uniform weights on the labelled levels: the gas bound up to the
factor 4^q, plus the 2q-th power of four times the exceptional fraction. -/
theorem gasLikeUpTo_moment {v : J → I → ℝ} {m q : ℕ} {δ β : ℝ} (h : gasLikeUpTo v m q δ β)
    (L : ℝ) :
    ∃ w : I → ℝ, (∀ i, w i ∈ Set.Icc 0 ((1/2:ℝ)^m)) ∧ ∑ i, w i=1 ∧
      slopeMoment w v q L ≤
        (4^q*(((2*q).choose q:ℝ)/4^q+exp (-(L^2*δ)/2))^m+(4*β)^(2*q))/2 := by
  classical
  obtain ⟨e,f,lam,c,B,hlam,hcard,hv⟩ := h
  have hpos : (0:ℝ) ≤ (1/2:ℝ)^m := by positivity
  let u : (Fin m → Bool) → ℝ := fun _ => (1/2:ℝ)^m
  -- the exceptional levels receive their gas vectors
  let v' : J → (Fin m → Bool) → ℝ := fun l S =>
    if S ∈ B then ∑ a, (if f a=l then c a+gasSlope lam a S else 0) else v l (e S)
  have hv' (a : Fin m) (S : Fin m → Bool) :
      |v' (f a) S-(c a+gasSlope lam a S)| ≤ |lam a|/(4*q) := by
    by_cases hS : S ∈ B
    · have hfill : v' (f a) S=c a+gasSlope lam a S := by
        dsimp only [v']
        rw [if_pos hS]
        simp only [f.injective.eq_iff]
        rw [sum_ite_eq' univ a,if_pos (mem_univ a)]
      rw [hfill,sub_self,abs_zero]
      positivity
    · dsimp only [v']
      rw [if_neg hS]
      exact hv S hS a
  have hgas := (near_gas_moment_le lam c v' f q hv' L).trans
    (excitation_product_le (δ:=δ) (fun a => lam a/2) q L fun a => by linarith only [hlam a])
  have hBw : ∑ S ∈ B, u S ≤ β := by
    dsimp only [u]
    rw [sum_const,nsmul_eq_mul]
    have h2 : (2:ℝ)^m*(1/2:ℝ)^m=1 := by
      rw [←mul_pow]
      norm_num
    calc
      (B.card:ℝ)*(1/2:ℝ)^m ≤ β*2^m*(1/2:ℝ)^m := mul_le_mul_of_nonneg_right hcard hpos
      _ = β := by rw [mul_assoc,h2,mul_one]
  have hper := slopeMoment_perturb (w:=u) (fun _ => hpos) (fun l S => v l (e S)) v' B hBw
    (fun S hS l => by dsimp only [v']; rw [if_neg hS]) q L
  obtain ⟨hw,hone⟩ := gas_weights (I:=I) e
  refine ⟨Function.extend e u 0,hw,hone,?_⟩
  rw [slopeMoment_extend]
  refine hper.trans ?_
  have h4 : (0:ℝ) ≤ 4^q := by positivity
  linarith only [mul_le_mul_of_nonneg_left hgas h4]

local instance : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance

/-- A gas of m excitations among the first r levels, with a fraction β of
its 2^m levels exempt, excludes s gates at every date of the octave
[T/2,T]. The exempt levels enter through (4β)^{2q} only. -/
theorem resonant_gas_edge_octave (n r m : ℕ) (hr : r ≤ Fintype.card (Fin (n+2) → Bool))
    {T L ρ δ β η B : ℝ} (hT : 0<T) (hL : |L| ≤ T) (hρ : 0<ρ) (hη : 0<η) (hB : 0 ≤ B)
    (q s : ℕ) (ε : ℝ) (hε : ε+B*η+ρ<3/4) :
    let R := firstRanks (Fin (n+2) → Bool) r hr
    let v (h : Coeff n) (l : PathLabel n) (i : R) :=
      FirstGate.ResponseWeights.localMean (WithLp.toLp 2 h) l i.val
    pathPauliDisorderLaw.real {ω | ∃ t ∈ Set.Icc (T/2) T, HasProjectiveCircuitApproximation (n+2) ε s
        (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t)} ≤
      pathPauliDisorderLaw.real {ω | B<‖pathHamiltonian (pathPauliDisorderShell ω n)‖} +
        ((fieldLaw n).real {h | ¬gasLikeUpTo (v h) m q δ β} +
          ((⌊T/(2*η)⌋₊:ℝ)+1)*(atMostQuarterCircuitEntropyBound (n+2) s*
            ((4^q*(((2*q).choose q:ℝ)/4^q+Real.exp (-(L^2*δ)/8))^m+(4*β)^(2*q))/2)/
              (1-(ε+B*η+ρ+1/4))^(2*q)) +
          4*Fintype.card (PathLabel n)*(r:ℝ)^2*(1/2:ℝ)^m*L^2/(T*ρ)) := by
  intro R v
  have hμ : 0 ≤ (4^q*(((2*q).choose q:ℝ)/4^q+Real.exp (-(L^2*δ)/8))^m+(4*β)^(2*q))/2 :=
    div_nonneg (add_nonneg (by positivity) ((even_two_mul q).pow_nonneg _)) (by norm_num)
  have h := moment_edge_octave n r hr hT hL hρ (by positivity : (0:ℝ)<(1/2:ℝ)^m) hμ hη hB q s ε hε
  refine h.trans (add_le_add le_rfl (add_le_add (add_le_add (measureReal_mono ?_) le_rfl) le_rfl))
  intro h hh hgas
  apply hh
  obtain ⟨w,hw,hone,hm⟩ := gasLikeUpTo_moment hgas (L/2)
  have he : -((L/2)^2*δ)/2=-(L^2*δ)/8 := by ring
  rw [he] at hm
  exact ⟨w,hw,hone,hm⟩

#print axioms slopeMoment_perturb
#print axioms resonant_gas_edge_octave
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge