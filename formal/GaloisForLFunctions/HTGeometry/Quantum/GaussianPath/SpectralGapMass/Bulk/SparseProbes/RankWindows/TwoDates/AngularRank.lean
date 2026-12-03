import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.RankFraction
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AngularError.Unequal.Geodesic

/-! # Addition of angular tolerances with exceptional spectral directions -/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows.TwoDates
open private basis from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.SpectralLaw
noncomputable section
private abbrev Bits (N : ℕ) := Fin N → Bool
private abbrev Reg (N : ℕ) := Matrix (Bits N) (Bits N) ℂ
variable {N : ℕ}

private def frame (X W : unitary (Reg N)) (d : Bits N → ℂ) :=
  X.val*(W.val*diagonal d*star W.val)

private theorem frame_unitary (X W : unitary (Reg N)) (d : Bits N → ℂ) (h : ∀ i, ‖d i‖=1) :
    frame X W d ∈ unitary (Reg N) := by
  have hd : diagonal d ∈ unitaryGroup (Bits N) ℂ := by
    rw [mem_unitaryGroup_iff,star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal,
      ←diagonal_one]
    congr 1
    funext i
    change d i * star (d i) = 1
    rw [mul_comm,Complex.star_def,Complex.conj_mul',h]
    norm_num
  exact mul_mem X.2 (mul_mem (mul_mem W.2 hd) (Unitary.star_mem W.2))

private theorem frame_sub (X W : unitary (Reg N)) (d f : Bits N→ℂ) :
    frame X W d-frame X W f=frame X W (d-f) := by
  have hd : diagonal (d-f)=diagonal d-diagonal f := (diagonal_sub d f).symm
  rw [frame,frame,frame,hd,mul_sub,sub_mul,mul_sub]

private theorem frame_norm (X W : unitary (Reg N)) (d : Bits N→ℂ) :
    ‖frame X W d‖=‖d‖ := by
  rw [frame,CStarRing.norm_mem_unitary_mul _ X.2,l2_opNorm_unitary_conj_eq W.2,l2_opNorm_diagonal]

private theorem frame_rank (X W : unitary (Reg N)) (d : Bits N→ℂ) (S : Finset (Bits N))
    (h : ∀ i∉S, d i=0) : (frame X W d).rank≤S.card := by
  apply ((rank_mul_le_right ..).trans ((rank_mul_le_left ..).trans (rank_mul_le_right ..))).trans
  rw [rank_diagonal,Fintype.card_subtype]
  exact card_le_card (fun i hi => by_contra fun hn => (mem_filter.mp hi).2 (h i hn))

private theorem endpoints (X Y : unitary (Reg N)) :
    let U := X⁻¹*Y
    let W := basis U
    frame X W 1=X.val ∧ frame X W (values U)=Y.val := by
  intro U W
  constructor
  · change X.val*(W.val*diagonal (fun _ => (1:ℂ))*star W.val)=X.val
    rw [diagonal_one,mul_one,W.2.2,mul_one]
  · rw [frame,←(values_spec U).2]
    change X.val*(W.val*(star W.val*(star X.val*Y.val)*W.val)*star W.val)=Y.val
    simp only [mul_assoc,←mul_assoc W.val (star W.val),W.2.2,one_mul,mul_one,
      ←mul_assoc X.val (star X.val),X.2.2]

/-- A rank-corrected fit can be made unitary by replacing only the relative
eigenvalues outside the ball. The endpoint changes on at most the allowed rank. -/
theorem unitary_trim (X Y : unitary (Reg N)) {e : ℝ} (he : 0≤e) (R : Reg N)
    (h : ‖Y.val-X.val-R‖≤e) :
    ∃ Z : unitary (Reg N), ‖Z.val-X.val‖≤e ∧ (Y.val-Z.val).rank≤R.rank := by
  classical
  let U := X⁻¹*Y
  let W := basis U
  let S := univ.filter fun i => e<‖1-values U i‖
  let f (i : Bits N) := if i∈S then 1 else values U i
  have hf i : ‖f i‖=1 := by
    by_cases hi : i∈S <;> simp only [f,hi,if_true,if_false,norm_one,(values_spec U).1]
  have hs : S.card≤R.rank := (physical_rank_iff Y X he R.rank).mp ⟨R,le_rfl,h⟩
  obtain ⟨hX,hY⟩ := endpoints X Y
  refine ⟨⟨_,frame_unitary X W f hf⟩,?_,?_⟩
  · change ‖frame X W f-X.val‖≤e
    conv_lhs => rw [←hX,frame_sub,frame_norm]
    apply (pi_norm_le_iff_of_nonneg he).mpr
    intro i
    by_cases hi : i∈S
    · simpa only [Pi.sub_apply,Pi.one_apply,f,if_pos hi,sub_self,norm_zero] using he
    · simpa only [Pi.sub_apply,Pi.one_apply,f,if_neg hi,norm_sub_rev (values U i) 1] using
        (not_lt.mp fun hh => hi (mem_filter.mpr ⟨mem_univ _,hh⟩))
  · change (Y.val-frame X W f).rank≤R.rank
    rw [←hY,frame_sub]
    exact (frame_rank X W _ S (fun i hi => by simp [f,hi,U])).trans hs

/-- The exceptional ranks add, while the two chordal errors add in angle. -/
theorem common_rank_chord (X Y Z : unitary (Reg N)) (R Q : Reg N) {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hab : a+b≤π/2)
    (hX : ‖X.val-Y.val-R‖≤2*sin a) (hZ : ‖Z.val-Y.val-Q‖≤2*sin b) :
    ∃ B : Reg N, B.rank≤R.rank+Q.rank ∧ ‖X.val-Z.val-B‖≤2*sin (a+b) := by
  have hsin {t : ℝ} (ht : 0≤t) (ht' : t≤π/2) : 0≤2*sin t :=
    mul_nonneg zero_le_two (sin_nonneg_of_nonneg_of_le_pi ht (by linarith only [ht',pi_pos]))
  obtain ⟨L,hL,hr⟩ := unitary_trim Y X (hsin ha (by linarith only [hab,hb])) R hX
  obtain ⟨M,hM,hq⟩ := unitary_trim Y Z (hsin hb (by linarith only [hab,ha])) Q hZ
  refine ⟨(X.val-L.val)+(M.val-Z.val),(rank_add_le_rank_add_rank ..).trans (Nat.add_le_add hr ?_),?_⟩
  · rw [show M.val-Z.val=(-1:Reg N)*(Z.val-M.val) by rw [neg_one_mul,neg_sub]]
    exact (rank_mul_le_right ..).trans hq
  · rw [show X.val-Z.val-((X.val-L.val)+(M.val-Z.val))=L.val-M.val by abel]
    exact AngularError.common_unitary_geodesic_chord L.2 Y.2 M.2 ha hb hab hL hM

#print axioms common_rank_chord
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows.TwoDates
