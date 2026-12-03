import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.TwoDates.AngularRank

/-! # Exact minimum rank for two fits to one unitary -/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows.TwoDates
open private basis from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.SpectralLaw
open private frame frame_unitary frame_rank frame_sub frame_norm endpoints from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.TwoDates.AngularRank
noncomputable section
private abbrev Bits (N : ℕ) := Fin N → Bool
private abbrev Reg (N : ℕ) := Matrix (Bits N) (Bits N) ℂ
variable {N : ℕ}

/-- A principal half phase bisects an admissible chord in angle. -/
private theorem scalar_midpoint (z : ℂ) (hz : ‖z‖=1) {a : ℝ} (ha : 0≤a) (hab : 2*a≤π/2)
    (h : ‖1-z‖≤2*sin (2*a)) :
    ∃ w : ℂ, ‖w‖=1 ∧ ‖1-w‖≤2*sin a ∧ ‖z-w‖≤2*sin a := by
  let t := z.arg
  let u (v : ℝ) := Complex.exp ((v:ℂ)*Complex.I)
  have ht : |t|≤π := abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le,Complex.arg_le_pi z⟩
  have hz' : u t=z := by
    simpa only [hz,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I z
  have ch (v : ℝ) (hv : |v|≤π) : ‖1-u v‖=2*sin (|v|/2) := by
    dsimp only [u]
    rw [_root_.RHTower.norm_one_sub_exp_mul_I,abs_sin_eq_sin_abs_of_abs_le_pi
      (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith only [hv,pi_pos]),
      abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [←hz',ch t ht] at h
  have hv : |t|/2≤2*a := (strictMonoOn_sin.le_iff_le
    ⟨by linarith only [abs_nonneg t,pi_pos],by linarith only [ht]⟩
    ⟨by linarith only [ha,pi_pos],hab⟩).mp (by linarith only [h])
  have hhalf : |t/2|≤π := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith only [ht,pi_pos]
  have hm : ‖1-u (t/2)‖≤2*sin a := by
    rw [ch _ hhalf,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    exact strictMonoOn_sin.monotoneOn ⟨by linarith only [abs_nonneg t,pi_pos],by linarith only [ht,pi_pos]⟩
      ⟨by linarith only [ha,pi_pos],by linarith only [ha,hab]⟩ (by linarith only [hv])
  have hu : ‖u (t/2)‖=1 := by simp [u,Complex.norm_exp]
  have hsq : u (t/2)*u (t/2)=z := by
    rw [←hz']
    dsimp only [u]
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  refine ⟨_,hu,hm,?_⟩
  rw [←hsq,show u (t/2)*u (t/2)-u (t/2)=u (t/2)*(u (t/2)-1) by ring,
    norm_mul,hu,one_mul,norm_sub_rev]
  exact hm

/-- Truncate a diagonal difference on a designated set of exceptional lines. -/
private theorem fit_frame (X W : unitary (Reg N)) (d f : Bits N→ℂ) (S : Finset (Bits N))
    {e : ℝ} (he : 0≤e) (h : ∀ i∉S, ‖d i-f i‖≤e) :
    ∃ R : Reg N, R.rank≤S.card ∧ ‖frame X W d-frame X W f-R‖≤e := by
  classical
  let g (i : Bits N) := if i∈S then d i-f i else 0
  refine ⟨frame X W g,frame_rank _ _ _ _ (fun i hi => if_neg hi),?_⟩
  rw [frame_sub,frame_sub,frame_norm]
  apply (pi_norm_le_iff_of_nonneg he).mpr
  intro i
  by_cases hi : i∈S
  · simpa only [Pi.sub_apply,g,if_pos hi,sub_self,norm_zero] using he
  · simpa only [Pi.sub_apply,g,if_neg hi,sub_zero] using h i hi

/-- A common unitary exists exactly when the sum of the two rank allowances
covers the relative spectral tail at twice the angular tolerance. -/
theorem shared_rank_iff (X Y : unitary (Reg N)) (r s : ℕ) {a : ℝ}
    (ha : 0≤a) (hab : 2*a≤π/2) :
    (∃ M : unitary (Reg N), ∃ R Q : Reg N, R.rank ≤ r ∧ Q.rank ≤ s ∧
      ‖X.val-M.val-R‖≤2*sin a ∧ ‖Y.val-M.val-Q‖≤2*sin a) ↔
      tailRank (X⁻¹*Y) (2*sin (2*a))≤r+s := by
  classical
  have hs : 0≤2*sin a := mul_nonneg zero_le_two
    (sin_nonneg_of_nonneg_of_le_pi ha (by linarith only [hab,pi_pos]))
  have hs' : 0≤2*sin (2*a) := mul_nonneg zero_le_two
    (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith only [hab,pi_pos]))
  constructor
  · rintro ⟨M,R,Q,hR,hQ,hX,hY⟩
    obtain ⟨F,hF,hfit⟩ := common_rank_chord Y M X Q R ha ha (by linarith only [hab]) hY hX
    rw [←two_mul] at hfit
    exact (physical_rank_iff Y X hs' _).mp ⟨F,by omega,hfit⟩
  · intro h
    let U := X⁻¹*Y
    let W := basis U
    let S := univ.filter fun i => 2*sin (2*a)<‖1-values U i‖
    obtain ⟨L,hLS,hL⟩ := exists_subset_card_eq (min_le_right r S.card)
    let F := S \ L
    have hF : F.card ≤ s := by
      have hcard := card_sdiff_of_subset hLS
      change S.card≤r+s at h
      dsimp only [F]
      omega
    have mid (i : Bits N) (hi : i∉S) := scalar_midpoint (values U i) ((values_spec U).1 i)
      ha hab (not_lt.mp fun hc => hi (mem_filter.mpr ⟨mem_univ _,hc⟩))
    let f (i : Bits N) := if i∈L then values U i else if hi : i∈S then 1 else (mid i hi).choose
    have hf i : ‖f i‖=1 := by
      by_cases hi : i∈L
      · simpa only [f,if_pos hi] using (values_spec U).1 i
      · by_cases hj : i∈S
        · simp only [f,if_neg hi,dif_pos hj,norm_one]
        · simpa only [f,if_neg hi,dif_neg hj] using (mid i hj).choose_spec.1
    obtain ⟨R,hR,hr⟩ := fit_frame X W 1 f L hs (fun i hi => by
      by_cases hj : i∈S
      · simpa only [Pi.one_apply,f,if_neg hi,dif_pos hj,sub_self,norm_zero] using hs
      · simpa only [Pi.one_apply,f,if_neg hi,dif_neg hj] using (mid i hj).choose_spec.2.1)
    obtain ⟨Q,hQ,hq⟩ := fit_frame X W (values U) f F hs (fun i hi => by
      by_cases hj : i∈L
      · simpa only [f,if_pos hj,sub_self,norm_zero] using hs
      · have ht : i∉S := fun hS => hi (mem_sdiff.mpr ⟨hS,hj⟩)
        simpa only [f,if_neg hj,dif_neg ht] using (mid i ht).choose_spec.2.2)
    obtain ⟨hX,hY⟩ := endpoints X Y
    exact ⟨⟨_,frame_unitary X W f hf⟩,R,Q,hR.trans (hL.le.trans (min_le_left ..)),hQ.trans hF,
      hX ▸ hr,hY ▸ hq⟩

#print axioms shared_rank_iff
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows.TwoDates
