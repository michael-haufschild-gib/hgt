import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Collisions.ReducedPacket
import GaloisForLFunctions.HTGeometry.Quantum.AttainedOrbitCircuitMaximum
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.PhaseBoxes

/-! # The projective phase orbit sampled densely at each exact pair coincidence -/
open Filter MeasureTheory Set Topology Matrix UnitAddTorus
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions.Maximum
noncomputable section
open SharpOccupation
open private continuous_relativeUnitPhasePacket relativeUnitPhasePacket_of_sub from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ShortArcHaar
open private relative_phase from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.PairFrequency
open private circuit_approx_phase from GaloisForLFunctions.HTGeometry.Quantum.AttainedOrbitCircuitMaximum

/-- A spectral assignment in the physical eigenbasis, in turns. -/
def packet {K : ℕ} (V : unitaryGroup (Fin K→Bool) ℂ) (p : (Fin K→Bool)→UnitAddCircle) : Register K :=
  V.val*diagonal (fun j => fourier 1 (p j))*star V.val

private theorem continuous_packet {K : ℕ} (V : unitaryGroup (Fin K→Bool) ℂ) : Continuous (packet V) := by
  have hphi (i : Fin K→Bool) : Continuous (fun p : (Fin K→Bool)→UnitAddCircle => fourier 1 (p i)) :=
    (fourier (T:=(1:ℝ)) 1).continuous.comp (continuous_apply i)
  have hd : Continuous (fun p : (Fin K→Bool)→UnitAddCircle => diagonal (fun j => fourier 1 (p j))) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases hij : i=j
    · subst j
      simpa using hphi i
    · simpa [Matrix.diagonal_apply_ne _ hij] using
        (continuous_const : Continuous (fun _ : (Fin K→Bool)→UnitAddCircle => (0:ℂ)))
  exact (continuous_const.mul hd).mul continuous_const

theorem packet_flow {K : ℕ} (H : selfAdjoint (Register K)) (t : ℝ) :
    packet H.2.isHermitian.eigenvectorUnitary (flow (fun l => -H.2.isHermitian.eigenvalues l/(2*Real.pi)) t)=
      unitaryEvolution H.val t := by
  rw [unitaryEvolution_spectral H.2.isHermitian,packet]
  let V := H.2.isHermitian.eigenvectorUnitary
  apply congrArg (fun f : (Fin K→Bool)→ℂ => V.val*diagonal f*star V.val)
  funext i
  rw [flow,fourier_coe_apply]
  congr 1
  push_cast
  field_simp

private theorem rephase {K s : ℕ} (V : unitaryGroup (Fin K→Bool) ℂ) (p : (Fin K→Bool)→UnitAddCircle)
    (c : UnitAddCircle) (ε : ℝ) :
    HasProjectiveCircuitApproximation K ε s (packet V (fun i => p i-c)) ↔
      HasProjectiveCircuitApproximation K ε s (packet V p) := by
  have eq : packet V (fun i => p i-c)=fourier 1 (-c) • packet V p := by
    rw [packet,packet,←Matrix.smul_mul,←Matrix.mul_smul,←diagonal_smul]
    apply congrArg (fun f : (Fin K→Bool)→ℂ => V.val*diagonal f*star V.val)
    funext i
    rw [sub_eq_add_neg,fourier_one_add]
    exact mul_comm ..
  rw [eq]
  exact circuit_approx_phase _ _ _ _ (norm_fourier_one _)

private theorem dense_clock {J : Type*} [Fintype J] (v : ℕ→J→UnitAddCircle)
    (hv : Tendsto (integerClockPrefixLaw v) atTop (𝓝 (finiteTorusHaarProbabilityMeasure J))) :
    DenseRange v := by
  intro x
  rw [mem_closure_iff]
  intro U hU hx
  by_contra hn
  have hskip (k : ℕ) : v k∉U := fun h => hn ⟨v k,h,⟨k,rfl⟩⟩
  have hzero (N : ℕ) : (integerClockPrefixLaw v N : Measure _) U=0 := by
    rw [integerClockPrefixLaw,ProbabilityMeasure.toMeasure_map,Measure.map_apply (measurable_of_finite _) hU.measurableSet]
    have he : (fun i : Fin (N+1) => v i.val) ⁻¹' U=∅ := Set.eq_empty_iff_forall_notMem.mpr fun i => hskip i
    rw [he,measure_empty]
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hv hU
  simp only [hzero,Filter.liminf_const,finiteTorusHaarProbabilityMeasure_toMeasure_eq_volume] at hl
  exact (hU.measure_pos volume ⟨x,hx⟩).not_ge hl

/-- If every sufficiently late coincidence of one ordered pair is affordable,
the entire subtorus where those two phases agree is affordable at the same error. -/
theorem cover_pair_packet {K : ℕ} (H : selfAdjoint (Register K))
    (hi : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) (i j : Fin K→Bool)
    (a ε : ℝ) (s : ℕ) (p : (Fin K→Bool)→UnitAddCircle) (heq : p i=p j) :
    let E := fun l => -H.2.isHermitian.eigenvalues l
    let w := fun l => E l/(2*Real.pi)
    E j<E i → (∀ t, a<t → flow w t i=flow w t j →
      HasProjectiveCircuitApproximation K ε s (unitaryEvolution H.val t)) →
      HasProjectiveCircuitApproximation K ε s (packet H.2.isHermitian.eigenvectorUnitary p) := by
  intro E w he hcover
  let hji : j≠i := fun h => he.ne (congrArg E h)
  let J := {k : Fin K→Bool // k≠i}
  let b : J := ⟨j,hji⟩
  let X := {z : J // z≠b}→UnitAddCircle
  let g := projectiveFrequency E i
  let τ := 2*Real.pi/(E i-E j)
  have hτ : 0<τ := div_pos (by positivity) (sub_pos.mpr he)
  have hpin : τ*g b=((-1:ℤ):ℝ)*(2*Real.pi) := by
    dsimp only [τ,g,b,projectiveFrequency]; push_cast; field_simp [(sub_pos.mpr he).ne']; ring
  obtain ⟨m,hm⟩ := exists_nat_gt (a/τ)
  let t (n : ℕ) := (m:ℝ)*τ+(n:ℝ)*τ
  let y (n : ℕ) : X := finiteClockPhasePoint (fun k : {z : J // z≠b} => g k.val) (t n)
  let V := H.2.isHermitian.eigenvectorUnitary
  let ins (x : X) := relativeUnitPhasePacket i (relativeUnitPhasePacket b x)
  have hs {u : (Fin K→Bool)→UnitAddCircle} (hu : u i=u j) :
      ins (fun l => u l.val.val-u i)=fun l => u l-u i := by
    have hb' : relativeUnitPhasePacket b (fun l : {z : J // z≠b} => u l.val.val-u i)=
        (fun l : J => u l.val-u i) := by
      rw [hu]
      funext l
      exact relativeUnitPhasePacket_of_sub b (fun z : J => u z.val) l
    dsimp only [ins]
    rw [hb']
    funext l
    exact relativeUnitPhasePacket_of_sub i u l
  let A := {x : X | HasProjectiveCircuitApproximation K ε s (packet V (ins x))}
  have ha : IsClosed A := by
    dsimp only [A]
    simp only [hasProjectiveCircuitApproximation_iff_infDist]
    exact isClosed_le ((Metric.continuous_infDist_pt _).comp ((continuous_packet V).comp
      ((continuous_relativeUnitPhasePacket i).comp (continuous_relativeUnitPhasePacket b)))) continuous_const
  have hd : DenseRange y := dense_clock y (pinned_phase_law g
    (maximallyProjectiveEnergy_projectiveFrequency_independent E (maximallyProjectiveEnergy_neg hi) i)
    b hτ.ne' (-1) hpin ((m:ℝ)*τ))
  have hsub : range y⊆A := by
    rintro _ ⟨n,rfl⟩
    let u := flow w (t n)
    have hsplit : u j=u i := by
      apply sub_eq_zero.mp
      rw [show u j-u i=finiteClockPhasePoint g (t n) b from relative_phase E i b (t n)]
      change (((t n)*(E j-E i)/(2*Real.pi):ℝ):UnitAddCircle)=0
      rw [show (t n)*(E j-E i)/(2*Real.pi)=-((m+n:ℕ):ℝ) by
        dsimp only [t,τ]; push_cast; field_simp [(sub_pos.mpr he).ne']; ring,AddCircle.coe_neg]
      have hn : (((m+n:ℕ):ℝ):UnitAddCircle)=0 :=
        (AddCircle.coe_eq_zero_iff 1).mpr ⟨((m+n:ℕ):ℤ),by simp [zsmul_eq_mul]⟩
      simp only [hn,neg_zero]
    have hy : y n=(fun l : {z : J // z≠b} => u l.val.val-u i) := by
      funext l
      exact (relative_phase E i l.val (t n)).symm
    change HasProjectiveCircuitApproximation K ε s (packet V (ins (y n)))
    rw [hy,hs hsplit.symm]
    apply (rephase V u (u i) ε).mpr
    rw [show packet V u=unitaryEvolution H.val (t n) from packet_flow H _]
    exact hcover _ (((div_lt_iff₀ hτ).mp hm).trans_le (le_add_of_nonneg_right (by positivity))) hsplit.symm
  have hp := closure_minimal hsub ha (hd (fun l : {z : J // z≠b} => p l.val.val-p i))
  change HasProjectiveCircuitApproximation K ε s (packet V (ins _)) at hp
  rw [hs heq] at hp
  exact (rephase V p (p i) ε).mp hp

#print axioms cover_pair_packet
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions.Maximum
