import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.PhaseMiranda.Lag
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.PhysicalSpeed.BoxIncrement
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.Iterated.Timeline
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.GaussianMaximumQuantiles
import GaloisForLFunctions.HTGeometry.PolynomialHermitianSpectrumGenericity

/-! # Genuine crossings on a full-measure displacement set

Maximal projectivity at the central Hamiltonian supplies the
witness for the displaced polynomial matrix family. The spectral
reflection excludes a uniform small circuit on the real line.
Local simulation excludes early crossings on the whole field cube. -/

open _root_.Matrix Finset
open Set MeasureTheory Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda
noncomputable section
open MomentVolume
variable {d q : ℕ} {ρ : ℝ}
open scoped Matrix.Norms.L2Operator
variable {D : ℕ} {B : ℝ}
open Dephasing.PairedFields Repulsion UniformResponse OrderedResponse FiniteDates Exponential
open SharpOccupation
variable {n : ℕ}
open LocalPatches LocalPatches.PhysicalSpeed PrescribedTimes PrecisionReturns ReturnExcursions.Iterated

def original (x : Coeff n) := crossing (generator x) (nearHilbertContinuousCircuitBudget (n+2)) 0
def visited (s : ℕ) (x : Coeff n) := firstVisit (generator x) (original x) s (1/10)
def Genuine (x : Coeff n) :=
  IsLeast {t : ℝ | 0 ≤ t ∧ 9/80 ≤ orbitCircuitDistance
    (generator x) (nearHilbertContinuousCircuitBudget (n+2)) t} (original x)

def Entropy (K : ℕ) := atMostQuarterCircuitEntropyBound K (nearHilbertContinuousCircuitBudget K)
    < ((2^(2^K-1) : ℕ):ℝ)

theorem genuine {x : Coeff n} (hh : Entropy (n+2))
    (hi : MaximallyProjectiveEnergy (energies x)) : Genuine x := by
  let K := n+2
  let H := generator x
  let P := nearHilbertContinuousCircuitBudget K
  let T := {t : ℝ | 0 ≤ t ∧ 9/80 ≤ orbitCircuitDistance H P t}
  have hT : T.Nonempty := by
    by_contra h
    have ht {t : ℝ} (h₀ : 0 ≤ t) :
        HasProjectiveCircuitApproximation K (9/80) P (unitaryEvolution H.val t) :=
      (hasProjectiveCircuitApproximation_iff_infDist ..).mpr
        (le_of_not_ge fun he => h ⟨t,h₀,he⟩)
    have ha (t : ℝ) : HasProjectiveCircuitApproximation K (9/80) P (unitaryEvolution H.val t) := by
      rcases le_total 0 t with h|h
      · exact ht h
      simpa only [neg_neg] using (ht (neg_nonneg.mpr h)).neg_time H
    let e : (Fin K → Bool) ≃ Fin (2^K-1+1) := (Fintype.equivFin _).trans
      (finCongr (by
        simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
        have : 0 < (2:ℕ)^K := by positivity
        omega))
    let V := hermitianEigenbasisUnitary H.2.isHermitian
    obtain ⟨z,hz⟩ := exists_coarsely_separated_spectral_reflection (s:=P) e V hh
    have hf := (uniform_circuit_budget_iff_all_spectral_phases e H
      (hi.comp_equiv e.symm) P _).mp ha (anchoredBooleanProjectivePhase z)
    rw [projectiveSpectralMatrix_anchoredBooleanProjectivePhase] at hf
    obtain ⟨c,hc,C,hC,he⟩ := hf
    exact (hz c hc C hC).not_ge (he.trans (by norm_num))
  have hc : IsClosed T := isClosed_Ici.inter
    (isClosed_le continuous_const (orbitCircuitDistance_lipschitz H P).continuous)
  have hb : BddBelow T := ⟨0,fun _ ht => ht.1⟩
  exact ⟨hc.csInf_mem hT hb,fun _ ht => csInf_le hb ht⟩

private def pencilAt (j : Fin d ↪ Fin (n+2)) (x : Coeff n) :
    Matrix (Index n) (Index n) (MvPolynomial (Fin d) ℂ) :=
  fun p q => ∑ l : PathLabel n,
    (MvPolynomial.C (x l:ℂ) + ∑ i, if l=axisIndex j i then MvPolynomial.X i else 0) *
      MvPolynomial.C (finitePauliMatrix (pathWord l) p q)

private theorem eval_pencilAt (j : Fin d ↪ Fin (n+2)) (x : Coeff n) (u : Inputs d) :
    (pencilAt j x).map (MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun i => (u i:ℂ))) =
      (generator (displaced j x u)).val := by
  let e := MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun i => (u i:ℂ))
  have hex (i : Fin d) : e (MvPolynomial.X i) = (u i:ℂ) :=
    MvPolynomial.eval₂_X (RingHom.id ℂ) (fun i => (u i:ℂ)) i
  have hec (z : ℂ) : e (MvPolynomial.C z) = z := MvPolynomial.eval₂Hom_C ..
  change (pencilAt j x).map e = _
  ext p q
  simp only [pencilAt,Matrix.map_apply,map_sum,map_mul,map_add,hec,
    apply_ite e,map_zero,hex,
    generator,pathHamiltonian_eq_sum,Matrix.sum_apply,Matrix.smul_apply,WithLp.ofLp_toLp,
    displaced,Complex.ofReal_add,Complex.ofReal_sum,smul_eq_mul,apply_ite Complex.ofReal,
    Complex.ofReal_zero]

private theorem same_spectrum {M N : Matrix (Index n) (Index n) ℂ}
    (hm : M.IsHermitian) (hn : N.IsHermitian) (he : M=N) :
    hm.eigenvalues=hn.eigenvalues := by
  subst N
  rfl

theorem full_slice {x : Coeff n} (hi : MaximallyProjectiveEnergy (energies x))
    (j : Fin d ↪ Fin (n+2)) :
    ∀ᵐ u ∂volume, MaximallyProjectiveEnergy (energies (displaced j x u)) := by
  have hm (u : Inputs d) :
      ((pencilAt j x).map (MvPolynomial.eval₂Hom (RingHom.id ℂ)
        (fun i => (u i:ℂ)))).IsHermitian := by
    rw [eval_pencilAt]
    exact (generator _).2.isHermitian
  have he (u) : (hm u).eigenvalues = energies (displaced j x u) :=
    same_spectrum (hm u) _ (eval_pencilAt j x u)
  have hg := (polynomialHermitianMatrixMaximalSet_dense_residual_fullMeasure
    (pencilAt j x) hm 0 (by rwa [he,displaced_zero])).2.2
  have hs : ∀ᵐ u ∂volume, u ∈ polynomialHermitianMatrixMaximalSet (pencilAt j x) hm :=
    ae_iff.mpr hg
  filter_upwards [hs] with u hu
  rw [←he]
  exact hu

/-- Any fixed power of K fits within the coupling-duration product
of the half-budget local compiler. -/
theorem polynomial_room (p : ℕ) :
    ∀ᶠ K : ℕ in atTop, 128 ≤ K.sqrt ∧
      (K:ℝ)^3 * (3*(K:ℝ)^p) ≤ travelProduct K := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt ((p+7)*2) (by norm_num : (1:ℝ)<2)
  filter_upwards [h.eventually_le_const zero_lt_one,eventually_ge_atTop (128*128)] with K ha hK
  have hs : 128 ≤ K.sqrt := Nat.le_sqrt.mpr hK
  have hk : 12 ≤ (K:ℝ) := by exact_mod_cast (show 12 ≤ K by omega)
  have hk' : 1 ≤ (K:ℝ) := by linarith only [hk]
  have h₁ : ((K:ℝ)^(p+7))^2 ≤ 2^K := by
    rw [←pow_mul]
    simpa only [one_mul] using (div_le_iff₀ (by positivity : (0:ℝ)<2^K)).mp ha
  have h₂ : ((2:ℝ)^(5*K.sqrt+26))^2 ≤ 2^K := by
    rw [←pow_mul]
    exact pow_le_pow_right₀ (by norm_num)
      (le_trans (b:=K.sqrt*K.sqrt) (by nlinarith only [hs]) (Nat.sqrt_le K))
  have h₃ : (K:ℝ)^(p+7)*2^(5*K.sqrt+26) ≤ 2^K :=
    le_of_sq_le_sq (by
      rw [mul_pow,sq ((2:ℝ)^K)]
      exact mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)) (by positivity)
  have h₄ : 3*((K:ℝ)+1)^2 ≤ (K:ℝ)^4 := by
    have ht : ((K:ℝ)+1)^2 ≤ (2*(K:ℝ))^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hk']) _
    nlinarith only [ht,mul_le_mul_of_nonneg_left (show 12 ≤ (K:ℝ)^2 by
      nlinarith only [hk]) (sq_nonneg (K:ℝ))]
  apply le_trans (b:=localCrossingWidth K)
  · rw [localCrossingWidth,le_div_iff₀ (by positivity)]
    apply le_trans _ h₃
    rw [pow_add (K:ℝ) p 7]
    convert mul_le_mul_of_nonneg_left h₄
      (show 0 ≤ ((K:ℝ)^p*(K:ℝ)^3)*2^(5*K.sqrt+26) by positivity) using 1 <;> ring
  · rw [travelProduct]
    exact le_mul_of_one_le_left (by unfold localCrossingWidth; positivity)
      (by linarith only [hk'])

theorem past {x : Coeff n} (hc : Genuine x) (hm : mass x ≤ ((n+2:ℕ):ℝ)^3)
    (hs : 128 ≤ (n+2).sqrt)
    (ht : ((n+2:ℕ):ℝ)^3 * (3*threshold (n+2) d) ≤ travelProduct (n+2)) :
    3*threshold (n+2) d ≤ original x := by
  let θ (l) := x (pathCoeffEquiv n l)
  let t := original x
  let P := nearHilbertContinuousCircuitBudget (n+2)
  have hb : ∀ l, |θ l| ≤ ((n+2:ℕ):ℝ)^3 :=
    fun l => (single_le_sum (f:=fun i => |x i|) (fun _ _ => abs_nonneg _)
      (mem_univ (pathCoeffEquiv n l))).trans hm
  by_contra! hh
  have h₀ : 0 ≤ t := hc.1.1
  have hy := capped_increment θ t hs (by positivity) hb
    (by rw [abs_of_nonneg h₀]; exact (mul_le_mul_of_nonneg_left hh.le (by positivity)).trans ht)
  unfold pathGateDistance at hy
  have he : numberedGenerator n θ=(generator x).val :=
    numberedGenerator_shell (WithLp.toLp 2 x)
  rw [he] at hy
  obtain ⟨z,hz,C,hC,h⟩ := (hasProjectiveCircuitApproximation_iff_infDist ..).mpr hy
  have h₁ : orbitCircuitDistance (generator x) P t ≤ 1/100 :=
    (hasProjectiveCircuitApproximation_iff_infDist ..).mp
      ⟨z,hz,C,hC.trans (Nat.div_le_self P 2),h⟩
  linarith only [h₁,show 9/80 ≤ orbitCircuitDistance (generator x) P t from hc.1.2]

#print axioms genuine
#print axioms full_slice
#print axioms polynomial_room
#print axioms past


end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda

/-! ## Essential jumps of the absolute first visit

The robust crossing is recomputed at each field. The two visits
can be required to come from any conull set of field changes.
Both are proper visits on chains with a full projective spectrum. -/

open Set MeasureTheory Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda
noncomputable section
open MomentVolume
variable {d q : ℕ} {ρ : ℝ}
open scoped Matrix.Norms.L2Operator
variable {D : ℕ} {B : ℝ}
open Dephasing.PairedFields Repulsion UniformResponse OrderedResponse FiniteDates Exponential
open SharpOccupation
variable {n : ℕ}
open LocalPatches LocalPatches.PhysicalSpeed PrescribedTimes PrecisionReturns ReturnExcursions.Iterated
open BlockDilations.AdaptiveCuts
open private aggregateSeamHorizon_le_sq from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.PhysicalHorizon

variable {x : Coeff n} {j : Fin d ↪ Fin (n+2)} {v : Inputs d → ℝ}
variable {S : Set (Inputs d)} {u : Inputs d} {t A R C : ℝ}

theorem Cluster.fit (hc : Cluster S v u t)
    (h : ∀ y ∈ S, Two (displaced j x y) (v y)) :
    Two (displaced j x u) t := by
  obtain ⟨p,hp,ht,hv⟩ := hc
  let V (y : Inputs d) (s : ℝ) :=
    unitaryEvolution (generator (displaced j x y)).val s
  have he : Tendsto (fun i => V (p i) (v (p i))) atTop (𝓝 (V u t)) :=
    (continuous_unitaryEvolution.tendsto _).comp
      ((((LevelCurves.field_continuous n).comp (continuous_displaced j x)).tendsto u
       |>.comp ht).prodMk_nhds hv)
  apply (hasProjectiveCircuitApproximation_iff_infDist ..).mpr
  apply le_of_tendsto (((Metric.continuous_infDist_pt _).tendsto _).comp he)
  exact Eventually.of_forall fun i => (hasProjectiveCircuitApproximation_iff_infDist ..).mp
    (h (p i) (hp i))

theorem Cluster.late (hc : Cluster S v u t)
    (h : ∀ y ∈ S, Genuine (displaced j x y) ∧ original (displaced j x y) ≤ v y)
    (hs : 128 ≤ (n+2).sqrt)
    (ht : ((n+2:ℕ):ℝ)^3 * (3*threshold (n+2) d) ≤ travelProduct (n+2))
    (hm : mass (displaced j x u) < ((n+2:ℕ):ℝ)^3) :
    3*threshold (n+2) d ≤ t := by
  obtain ⟨p,hp,hu,hv⟩ := hc
  have hmc : Continuous (fun u => mass (displaced j x u)) :=
    continuous_finsetSum _ fun l _ => ((continuous_apply l).comp (continuous_displaced j x)).abs
  apply ge_of_tendsto hv
  filter_upwards [((hmc.tendsto _).comp hu).eventually_le_const hm] with i hi
  have hi' := h _ (hp i)
  exact (past hi'.1 hi hs ht).trans hi'.2

def Essential (j : Fin d ↪ Fin (n+2)) (x : Coeff n) (R : ℝ) : Prop :=
  ∀ (S : Set (Inputs d)), (∀ᵐ u ∂volume, u ∈ S) →
    ∀ s : ℕ, s ≤ 2 →
      PairJump (cube (n+2) d) {u | u ∈ S ∧ MaximallyProjectiveEnergy (energies (displaced j x u))
        ∧ Genuine (displaced j x u)} (fun u => visited s (displaced j x u)) R

theorem essential (hi : Universal j x) (he : Entropy (n+2))
    (hp : MaximallyProjectiveEnergy (energies x))
    (hf : Floor x (A/((n+2:ℕ):ℝ)) R)
    (hR : R ≤ ((n+2:ℕ):ℝ)^2) (hA : A ≤ ((n+2:ℕ):ℝ)) (hC : 0 < C)
    (hk : 25 ≤ n+2) (hd : 18*mesh A C < d)
    (hb : mass x ≤ ((n+2:ℕ):ℝ)^2)
    (hl : mass x ≤ (C-1)*((n+2:ℕ):ℝ))
    (hs : 128 ≤ (n+2).sqrt)
    (ht : ((n+2:ℕ):ℝ)^3 * (3*threshold (n+2) d) ≤ travelProduct (n+2)) :
    Essential j x R := by
  have hj : d ≤ n+2 := by simpa using Fintype.card_le_of_injective j j.injective
  have hm (u) (hu : u ∈ cube (n+2) d) : mass (displaced j x u) ≤ C*((n+2:ℕ):ℝ) := by
    apply (displaced_mass j x hu).trans
    linarith only [hl,(Nat.cast_le (α:=ℝ)).mpr hj]
  intro S hS s hh
  let T := {u | u ∈ S ∧ MaximallyProjectiveEnergy (energies (displaced j x u))
    ∧ Genuine (displaced j x u)}
  have hT : Dense T := by
    apply Measure.dense_of_ae (μ:=volume)
    filter_upwards [hS,full_slice hp j] with u hu hu'
    exact ⟨hu,hu',genuine he hu'⟩
  let v (u) := visited s (displaced j x u)
  have hu (u) := (firstVisit_isLeast (generator (displaced j x u)) (original (displaced j x u)) s
    (by norm_num : (0:ℝ) < 1/10)).1
  have hit (u) (_ : u ∈ T) : Two (displaced j x u) (v u) := by
    obtain ⟨z,hz,D,hD,h⟩ := (hu u).2
    exact ⟨z,hz,D,hD.trans hh,h⟩
  have hor (u) (h : u ∈ T) : Genuine (displaced j x u) ∧ original (displaced j x u) ≤ v u :=
    ⟨h.2.2,(hu u).1⟩
  apply of_cluster hT
  intro w hw
  have hfit (u) (h : u ∈ cube (n+2) d) := (hw u h).fit hit
  refine lag hf (radius_pos (by omega)).le (lag_price hk hj hR) hfit ?_
  refine no_selection hi rfl ((div_le_iff₀ (by positivity)).mpr
    (by rw [one_mul];exact hA)) hC hm hd ?_ hfit
  intro u h
  exact (hw _ h).late hor hs ht ((bound_mass (by omega) _ _ hb h).trans_lt
    (sub_lt_self _ zero_lt_one))

/-- Fix a sufficiently large, constant number of longitudinal sites,
chosen before sampling. Almost surely on every sufficiently long prefix
the first visits for zero, one and two gates have essential oscillation
above a fixed multiple of the superlinear exclusion horizon. -/
theorem gaussian_first_visit_jumps :
    ∃ δ > (0:ℝ), ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ j : (∀ k, Mask (k+1)),
      ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, ∀ h : d ≤ k+3,
        Essential (j k ⟨d,Nat.lt_succ_of_le h⟩) (draw (k+1) ω)
          (δ*aggregateSeamHorizon ((k+3:ℕ):ℝ)) := by
  obtain ⟨τ,hτ,A,_,δ,hδ,hfloor⟩ := gaussian_aggregate_gate_floor
  obtain ⟨_,b,_,hb,hm⟩ := gaussian_path_eventual_coefficient_mass
  let C := 13+b
  let δ' := min δ 1
  refine ⟨δ',lt_min hδ zero_lt_one,18*mesh A C+16,?_⟩
  intro d hd j
  have h₁ := tendsto_add_atTop_nat 1
  have h₃ := tendsto_add_atTop_nat 3
  have hK : Tendsto (fun k : ℕ => ((k+3:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h₃
  filter_upwards [gaussian_interpolation j,hfloor,hm,Retimed.light,
    gaussian_path_all_prefixes_maximally_projective] with ω hi hf hh hl hp
  filter_upwards [hi,h₁.eventually hf,h₁.eventually hh,hl,eventually_ge_atTop 25,
    h₃.eventually eventually_nearHilbertContinuousCircuitEntropy_lt_projectiveBooleanCarrier,
    h₃.eventually (aggregateSeamHorizon_le_sq (min_le_right δ 1)),
    h₃.eventually (polynomial_room (1+80*(d+1)^2)),
    hK.eventually (eventually_ge_atTop A),hK.eventually (eventually_ge_atTop (4/τ))]
    with k hu hfl hmass hb' hk he hr ht ha hτ' hd'
  let K := ((k+3:ℕ):ℝ)
  let x := draw (k+1) ω
  let i : Orders (k+1) := ⟨d,Nat.lt_succ_of_le hd'⟩
  have hpos : 1 ≤ K := by unfold K; exact_mod_cast (show 1 ≤ k+3 by omega)
  have hH : 0 ≤ aggregateSeamHorizon K :=
    div_nonneg (Real.rpow_nonneg (zero_le_one.trans hpos) _)
      (Real.rpow_nonneg (Real.log_nonneg hpos) _)
  have hF : Floor x (A/K) (δ'*aggregateSeamHorizon K) := by
    intro t ht₀ ht₁ h
    have hA := (div_le_iff₀ (zero_lt_one.trans_le hpos)).mp ht₀
    have he' := hfl t (by rw [mul_comm];exact hA)
      (ht₁.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hH)) 4 h
    have he'' : τ*K < 4 := by simpa only [Nat.cast_ofNat] using he'
    exact he''.not_ge (by rw [mul_comm]; exact (div_le_iff₀ hτ).mp hτ')
  have hC : 0 < C := by unfold C; positivity
  refine essential (hu i (by dsimp [i]; omega)) he (hp k) hF hr ha hC (by omega)
    (by dsimp [i]; omega) hb' ?_ ht.1 ht.2
  rw [show C-1 = 12+b by unfold C; ring]
  exact path_pauli_coefficient_mass_le (pathPauliDisorderShell ω (k+1)) b hmass.2

#print axioms Cluster.fit
#print axioms essential
#print axioms gaussian_first_visit_jumps


end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda
