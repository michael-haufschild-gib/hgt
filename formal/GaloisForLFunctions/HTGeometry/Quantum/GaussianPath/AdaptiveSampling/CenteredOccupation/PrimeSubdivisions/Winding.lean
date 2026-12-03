import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.CenteredOccupation.LargeCharge

/-! # Short resonances on prime subdivisions of a clock -/

open Filter Finset MeasureTheory Real Topology
namespace GaloisForLFunctions.HTGeometry.AdaptiveSampling.CenteredOccupation.PrimeSubdivisions
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Every affine translate of the subdivided clock retains a specified
fraction of Haar volume in every cube of side y. -/
def HasAffineCubeFloor (ω : I → ℝ) (τ y : ℝ) (B : ℕ) : Prop :=
  ∀ (u : ℝ) (c : UnitAddTorus I), (ENNReal.ofReal y)^Fintype.card I*(ENNReal.ofReal (1/2:ℝ))^B ≤
    atTop.liminf (fun N => (integerClockPrefixLaw (fun n => finiteClockPhasePoint ω (u+(n:ℝ)*τ)) N :
      Measure (UnitAddTorus I)) (arcBox c (fun _ => y)))

private theorem short_resonance (ω : I → ℝ) (hi : RationallyIndependentFrequency ω)
    {τ y : ℝ} (hτ : τ≠0) (hy : 0<y) (hy' : y≤1) (B : ℕ) (hB : 2/y≤(B:ℝ))
    (hf : ¬HasAffineCubeFloor ω τ y B) :
    ∃ (w : I → ℤ) (l : ℤ), w≠0 ∧ chargeOn w univ<B ∧
      τ*finiteTorusCharacterDetuning w ω=(l:ℝ)*(2*π) := by
  obtain ⟨w,l,hl,hg⟩ := exists_resonance_generator ω hi hτ
  by_cases hz : w=0
  · exfalso
    apply hf
    have hfree : FreeAtStep ω τ := by
      intro v j hj
      obtain ⟨r,rfl⟩ := hg v j hj
      funext i
      simp [hz]
    intro u c
    have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (affine_phaseLaw ω τ u hfree)
      (isOpen_arcBox c (fun _ => y))
    rw [finiteTorusHaarProbabilityMeasure_toMeasure_eq_volume,volume_arcBox _ _ (fun _ => hy'),
      prod_const,card_univ] at h
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one' (by norm_num) _)).trans h
  have hs : chargeOn w univ<B := by
    by_contra! h
    exact hf fun u c => large_charge_cube ω u τ w hg hy hy' B hB h c
  exact ⟨w,l,hz,hs,hl⟩

omit [DecidableEq I] in
private theorem scaled_charge (a : ℤ) (m : I → ℤ) :
    chargeOn (fun i => a*m i) univ=a.natAbs*chargeOn m univ := by
  simp only [chargeOn,Int.natAbs_mul,mul_sum]

omit [DecidableEq I] in
/-- A short charge at subdivision p is a nonzero multiple of the coarse
charge. Its multiplier is smaller than p, so p divides the coarse winding. -/
private theorem prime_divides_winding (ω : I → ℝ) {τ : ℝ} (m : I → ℤ) (k : ℤ)
    (hk : τ*finiteTorusCharacterDetuning m ω=(k:ℝ)*(2*π))
    (hg : ∀ (w : I → ℤ) (j : ℤ), τ*finiteTorusCharacterDetuning w ω=(j:ℝ)*(2*π) →
      ∃ a : ℤ, w=fun i => a*m i)
    {p B : ℕ} (hp : p.Prime) (hpB : B≤p) (w : I → ℤ) (j : ℤ)
    (hw : w≠0) (hshort : chargeOn w univ<B)
    (hj : (τ/p)*finiteTorusCharacterDetuning w ω=(j:ℝ)*(2*π)) :
    0<chargeOn m univ ∧ chargeOn m univ<B ∧ p∣k.natAbs := by
  have hp0 : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcoarse : τ*finiteTorusCharacterDetuning w ω=(((p:ℤ)*j:ℤ):ℝ)*(2*π) := by
    push_cast
    field_simp [hp0] at hj
    linear_combination hj
  obtain ⟨a,ha⟩ := hg w ((p:ℤ)*j) hcoarse
  have ha0 : a≠0 := by
    rintro rfl
    apply hw
    ext i
    simpa only [zero_mul,Pi.zero_apply] using congrFun ha i
  have hm : ∃ i, m i≠0 := by
    by_contra! he
    exact hw (ha.trans (funext fun i => by simp [he i]))
  obtain ⟨i,hi⟩ := hm
  have hm0 : 0<chargeOn m univ := (Int.natAbs_pos.mpr hi).trans_le
    (single_le_sum (f:=fun i => (m i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i))
  rw [ha,scaled_charge] at hshort
  have ha' : a.natAbs<p := (Nat.le_mul_of_pos_right a.natAbs hm0).trans_lt (hshort.trans_le hpB)
  refine ⟨hm0,(Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr ha0)).trans_lt hshort,?_⟩
  have hd : finiteTorusCharacterDetuning w ω=(a:ℝ)*finiteTorusCharacterDetuning m ω := by
    simp only [ha,finiteTorusCharacterDetuning,Int.cast_mul,mul_assoc,mul_sum]
  have hreal : ((a*k:ℤ):ℝ)*(2*π)=(((p:ℤ)*j:ℤ):ℝ)*(2*π) := by
    rw [hd,mul_left_comm,hk] at hcoarse
    simpa only [Int.cast_mul,mul_assoc] using hcoarse
  have he : a*k=(p:ℤ)*j := by
    exact_mod_cast (mul_right_cancel₀ (show (2:ℝ)*π≠0 by positivity) hreal)
  have hdvd : p∣a.natAbs*k.natAbs := ⟨j.natAbs,by simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs he⟩
  exact (hp.dvd_mul.mp hdvd).resolve_left (fun h => (Nat.le_of_dvd (Int.natAbs_pos.mpr ha0) h).not_gt ha')

omit [DecidableEq I] in
private theorem bounded_detuning (ω : I → ℝ) (m : I → ℤ) {W : ℝ} (hW : ∀ i, |ω i|≤W) :
    |finiteTorusCharacterDetuning m ω|≤(chargeOn m univ:ℝ)*W := by
  unfold finiteTorusCharacterDetuning
  calc
    _ ≤ ∑ i, |(m i:ℝ)*ω i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ((m i).natAbs:ℝ)*W := sum_le_sum fun i _ => by
      rw [abs_mul,Nat.cast_natAbs,Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (hW i) (abs_nonneg _)
    _ = _ := by simp only [chargeOn,Nat.cast_sum,sum_mul]

/-- All exceptional prime subdivisions divide one positive integer. If
there is any exceptional prime, its common winding is bounded by the
elapsed step times the bandwidth times the cutoff in absolute charge. -/
theorem prime_cube_floor (ω : I → ℝ) (hi : RationallyIndependentFrequency ω)
    {τ y W : ℝ} (hτ : τ≠0) (hW : 0≤W) (hw : ∀ i, |ω i|≤W)
    (hy : 0<y) (hy' : y≤1) (B : ℕ) (hB : 2/y≤(B:ℝ)) :
    ∃ Q : ℕ, 0<Q ∧ (Q=1 ∨ Q*(2*π)≤|τ| *B*W) ∧
      ∀ p : ℕ, p.Prime → B≤p → ¬p∣Q → HasAffineCubeFloor ω (τ/p) y B := by
  classical
  by_cases hall : ∀ p : ℕ, p.Prime → B≤p → HasAffineCubeFloor ω (τ/p) y B
  · exact ⟨1,by decide,Or.inl rfl,fun p hp h _ => hall p hp h⟩
  obtain ⟨m,k,hk,hg⟩ := exists_resonance_generator ω hi hτ
  have bad (p : ℕ) (hp : p.Prime) (hb : B≤p) (hf : ¬HasAffineCubeFloor ω (τ/p) y B) :
      0<chargeOn m univ ∧ chargeOn m univ<B ∧ p∣k.natAbs := by
    obtain ⟨w,j,hz,hs,hj⟩ := short_resonance ω hi (div_ne_zero hτ (Nat.cast_ne_zero.mpr hp.ne_zero)) hy hy' B hB hf
    exact prime_divides_winding ω m k hk hg hp hb w j hz hs hj
  push Not at hall
  obtain ⟨p,hp,hpb,hpf⟩ := hall
  obtain ⟨hm,hsmall,_⟩ := bad p hp hpb hpf
  have hk0 : k≠0 := by
    rintro rfl
    simp only [Int.cast_zero,zero_mul] at hk
    have hzero := hi m ((mul_eq_zero.mp hk).resolve_left hτ)
    simp [hzero,chargeOn] at hm
  refine ⟨k.natAbs,Int.natAbs_pos.mpr hk0,Or.inr ?_,fun p hp hb hd => by
    by_contra hf
    exact hd (bad p hp hb hf).2.2⟩
  have he := congrArg abs hk
  simp only [abs_mul,abs_of_pos pi_pos,abs_of_pos (show (0:ℝ)<2 by norm_num)] at he
  rw [Nat.cast_natAbs,Int.cast_abs,←he]
  calc
    _ ≤ |τ| *((chargeOn m univ:ℝ)*W) := mul_le_mul_of_nonneg_left (bounded_detuning ω m hw) (abs_nonneg _)
    _ ≤ _ := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hsmall.le) (abs_nonneg τ)) hW

#print axioms prime_cube_floor
end
end GaloisForLFunctions.HTGeometry.AdaptiveSampling.CenteredOccupation.PrimeSubdivisions
