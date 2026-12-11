import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ScalarMidpoint
import GaloisForLFunctions.RHTower.UniversalPhaseCoherenceEntropy

/-! # Spectral form factor at odd multiples of the original return midpoint

The signed branch determines every odd normalized trace intensity to second order
in the accumulated angular error. The center is the squared Hamming imbalance.
-/
open Matrix Filter Set MeasureTheory Finset RHTower
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait
open EmptyVisitFlux.Subdivisions PrecisionReturns
noncomputable section

private theorem pair_distortion {p q a b z : ℂ} {δ : ℝ}
    (hp : ‖p‖=1) (hq : ‖q‖=1) (ha : a=1 ∨ a=(-1)) (hb : b=1 ∨ b=(-1))
    (hpz : ‖p-z*a‖ ≤ δ) (hqz : ‖q-z*b‖ ≤ δ) :
    |‖p-q‖^2-‖a-b‖^2| ≤ 4*δ^2 := by
  have hδ := (norm_nonneg _).trans hpz
  by_cases h : a=b
  · rw [h] at hpz ⊢
    have hh := norm_sub_le_norm_sub_add_norm_sub p (z*b) q
    rw [norm_sub_rev (z*b) q] at hh
    have hs : ‖p-q‖^2 ≤ (2*δ)^2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith only [hh,hpz,hqz]) 2
    simpa [mul_pow,show (2:ℝ)^2=4 by norm_num] using hs
  · have hab : a= -b := by rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all
    have hs : ‖p+q‖ ≤ 2*δ := by
      rw [show p+q=(p-z*a)+(q-z*b) by rw [hab]; ring]
      linarith only [norm_add_le (p-z*a) (q-z*b),hpz,hqz]
    have henergy := parallelogram_law_with_norm ℂ p q
    rw [hp,hq] at henergy
    have hs' := pow_le_pow_left₀ (norm_nonneg _) hs 2
    have hm : ‖a-b‖^2=4 := by rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num at *
    rw [hm,show ‖p-q‖^2-4= -(‖p+q‖^2) by linarith only [henergy],abs_neg,abs_of_nonneg (sq_nonneg _)]
    linarith only [hs']

/-- Pairwise chord energy converts a uniform phase shadow into a quadratic
bound on normalized trace intensity, regardless of how the signs are split. -/
private theorem packet_trace {I : Type*} [Fintype I] [Nonempty I] (p b : I → ℂ)
    {z : ℂ} {δ : ℝ} (hp : ∀ i, ‖p i‖=1) (hb : ∀ i, b i=1 ∨ b i=(-1))
    (hclose : ∀ i, ‖p i-z*b i‖ ≤ δ) :
    |‖equalPhaseAmplitude p‖^2-‖equalPhaseAmplitude b‖^2| ≤ 2*δ^2 := by
  let D : ℝ := Fintype.card I
  have hD : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
  have hb₁ (i : I) : ‖b i‖=1 := by rcases hb i with hi|hi <;> simp [hi]
  have hpair := fun i j => pair_distortion (hp i) (hp j) (hb i) (hb j) (hclose i) (hclose j)
  have hdist : |phasePairwiseSqEnergy p-phasePairwiseSqEnergy b| ≤ D*(D*(4*δ^2)) := by
    simp only [phasePairwiseSqEnergy,←Finset.sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : I, ∑ _j : I, 4*δ^2 := sum_le_sum fun i _ =>
                (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hpair i j)
         _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,D]
  rw [phasePairwiseSqEnergy_eq_two_card_sq_mul_fidelityDeficit p hp,
    phasePairwiseSqEnergy_eq_two_card_sq_mul_fidelityDeficit b hb₁] at hdist
  change |2*D^2*(1-_)-2*D^2*(1-_)| ≤ _ at hdist
  rw [show 2*D^2*(1-‖equalPhaseAmplitude p‖^2)-2*D^2*(1-‖equalPhaseAmplitude b‖^2)=
    -(2*D^2)*(‖equalPhaseAmplitude p‖^2-‖equalPhaseAmplitude b‖^2) by ring,
    abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 2*D^2)] at hdist
  exact (mul_le_mul_iff_right₀ (by positivity : 0<2*D^2)).mp
    (hdist.trans_eq (by ring))

private theorem power_shadow {p w : ℂ} (hp : ‖p‖=1) (hw : ‖w‖=1) (q : ℕ) :
    ‖p^q-w^q‖ ≤ q*‖p-w‖ := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ,pow_succ,show p^q*p-w^q*w=(p^q-w^q)*p+w^q*(p-w) by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul,norm_pow,hp,hw,one_pow,mul_one,one_mul,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih le_rfl

/-- The number of negative eigenlines; the anchor is positive. -/
def negativeSignCount {d : ℕ} (x : Fin d → Bool) := (univ.filter fun i => x i=true).card

private theorem sign_cases {d : ℕ} (x : Fin d → Bool) (i : Fin (d+1)) :
    anchoredBooleanPacket x i=1 ∨ anchoredBooleanPacket x i=(-1) := by
  refine Fin.cases (Or.inl rfl) (fun j => ?_) i
  cases hx : x j <;> simp [anchoredBooleanPacket,hx]

private theorem sign_sum {d : ℕ} (x : Fin d → Bool) :
    ∑ i, anchoredBooleanPacket x i = ((d+1:ℕ):ℂ)-2*(negativeSignCount x:ℂ) := by
  rw [Fin.sum_univ_succ]
  change 1+(∑ i : Fin d, if x i then (-1:ℂ) else 1) = _
  have h (i : Fin d) : (if x i then (-1:ℂ) else 1)=1-2*(if x i=true then 1 else 0) := by cases x i <;> norm_num
  simp_rw [h]
  rw [sum_sub_distrib,←mul_sum]
  simp [negativeSignCount,Finset.sum_boole]
  ring

/-- At every odd multiple of the half-date, the squared trace per dimension
squared is centered at the same squared Hamming imbalance. -/
theorem odd_midpoint_trace {K d : ℕ} (H : selfAdjoint (Register K))
    (e : (Fin K → Bool) ≃ Fin (d+1)) (t : ℝ) (x : Fin d → Bool)
    (hshadow : ∃ z : ℂ, ‖z‖=1 ∧ ‖unitaryEvolution H.val (t/2)-z •
      anchoredSpectralBooleanReflection e H.2.isHermitian.eigenvectorUnitary x‖ ≤ 1/19) (m : ℕ) :
    let D : ℝ := d+1
    let q := 2*m+1
    |(‖(unitaryEvolution H.val (q*(t/2))).trace‖ / D)^2 -
      (1-2*(negativeSignCount x:ℝ)/D)^2| ≤ 2*((q:ℝ)/19)^2 := by
  intro D q
  obtain ⟨z,hz,hshadow⟩ := hshadow
  let V := H.2.isHermitian.eigenvectorUnitary
  let p (i : Fin K → Bool) := anchorPhase H.2.isHermitian.eigenvalues i (t/2)
  let b := anchoredBooleanPacket x ∘ e
  have hp (i) : ‖p i‖=1 := by simp [p,anchorPhase,Complex.norm_exp]
  have hb (i) := sign_cases x (e i)
  have hb₁ (i) : ‖b i‖=1 := by rcases hb i with h|h <;> simp [b,h]
  have hU : unitaryEvolution H.val (t/2)=V.val*diagonal p*star V.val := unitaryEvolution_spectral H.2.isHermitian _
  rw [hU,anchoredSpectralBooleanReflection] at hshadow
  change ‖V.val*diagonal p*star V.val-z • (V.val*diagonal b*star V.val)‖ ≤ _ at hshadow
  rw [← Matrix.smul_mul,← Matrix.mul_smul,← Matrix.diagonal_smul,← Matrix.sub_mul,
    ← Matrix.mul_sub,Matrix.diagonal_sub,l2_opNorm_unitary_conj_eq V.property,Matrix.l2_opNorm_diagonal] at hshadow
  have he (i) : ‖p i-z*b i‖ ≤ 1/19 := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/19)).mp hshadow i
  have hodd (i) : b i^q=b i := by
    rcases hb i with h|h <;> change anchoredBooleanPacket x (e i)^q=anchoredBooleanPacket x (e i) <;>
      rw [h] <;> simp [q,pow_add,pow_mul]
  have hh (i) : ‖p i^q-z^q*b i‖ ≤ (q:ℝ)/19 := by
    have h := power_shadow (hp i) (by rw [norm_mul,hz,hb₁,one_mul] : ‖z*b i‖=1) q
    rw [mul_pow,hodd] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (he i) (Nat.cast_nonneg q)).trans_eq (by ring))
  have htrace := packet_trace (fun i => p i^q) b (fun i => by rw [norm_pow,hp,one_pow]) hb hh
  have hdim : Fintype.card (Fin K → Bool)=d+1 := (Fintype.card_congr e).trans (Fintype.card_fin _)
  have hD : 0<D := by dsimp only [D]; positivity
  have hspectrum : unitaryEvolution H.val (q*(t/2))=V.val*diagonal (fun i => p i^q)*star V.val := by
    rw [unitaryEvolution_spectral H.2.isHermitian]
    congr 2
    apply congrArg Matrix.diagonal
    funext i
    dsimp only [p,anchorPhase]
    rw [←Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hTr : (unitaryEvolution H.val (q*(t/2))).trace=∑ i, p i^q := by
    rw [hspectrum,Matrix.trace_mul_cycle,V.property.1,one_mul,Matrix.trace_diagonal]
  have hsum : ∑ i, b i=((d+1:ℕ):ℂ)-2*(negativeSignCount x:ℂ) := (e.sum_comp _).trans (sign_sum x)
  simp only [equalPhaseAmplitude,HilbertMetric.hilbertCentroid,norm_smul,hdim,Nat.cast_succ,
    Real.norm_eq_abs,abs_inv,show |(d:ℝ)+1|=D from abs_of_pos hD,hsum,←hTr] at htrace
  have hn : ‖(d:ℂ)+1-2*(negativeSignCount x:ℂ)‖=|D-2*(negativeSignCount x:ℝ)| := calc
    _ = ‖((D-2*(negativeSignCount x:ℝ):ℝ):ℂ)‖ := by simp [D]
    _ = _ := Complex.norm_real _
  have ha : 1-2*(negativeSignCount x:ℝ)/D = D⁻¹*(D-2*(negativeSignCount x:ℝ)) := by
    field_simp [hD.ne']
  rw [hn,mul_pow D⁻¹ |D-2*(negativeSignCount x:ℝ)|,sq_abs] at htrace
  rw [ha,mul_pow D⁻¹ (D-2*(negativeSignCount x:ℝ)),div_eq_inv_mul]
  exact htrace

/-- The physical first scalar return from the first near-Hilbert crossing
has one branch weight controlling its entire sequence of odd trace replicas. -/
theorem gaussian_original_scalar_trace :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
      let P := nearHilbertContinuousCircuitBudget K
      ∃ σ > (0:ℝ), orbitCircuitDistance H P σ=9/80 ∧
        (∀ t ∈ Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        ∀ (d : ℕ) (e : (Fin K → Bool) ≃ Fin (d+1)),
          let v := firstVisit H σ 0 (1/10)
          let D : ℝ := d+1
          ∃ x : Fin d → Bool,
            (∃ z : ℂ, ‖z‖=1 ∧ ‖unitaryEvolution H.val (v/2)-z •
              anchoredSpectralBooleanReflection e H.2.isHermitian.eigenvectorUnitary x‖ ≤ 1/19) ∧
            ∀ m : ℕ, let q := 2*m+1
              |(‖(unitaryEvolution H.val (q*(v/2))).trace‖ / D)^2 -
                (1-2*(negativeSignCount x:ℝ)/D)^2| ≤ 2*((q:ℝ)/19)^2 := by
  filter_upwards [gaussian_original_scalar_midpoint_sign] with ω h
  filter_upwards [h] with k h
  intro K u H P
  obtain ⟨σ,hσ,hlevel,hpre,hbranch⟩ := h
  refine ⟨σ,hσ,hlevel,hpre,?_⟩
  intro d e v D
  obtain ⟨x,hx,_⟩ := hbranch d e
  exact ⟨x,hx,odd_midpoint_trace H e v x hx⟩

#print axioms odd_midpoint_trace
#print axioms gaussian_original_scalar_trace
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait
