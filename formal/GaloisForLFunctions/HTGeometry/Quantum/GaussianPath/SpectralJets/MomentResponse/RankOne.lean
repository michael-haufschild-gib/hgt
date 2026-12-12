import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Condition

/-! # An offset or a fitted time direction costs at most one pivot -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse
noncomputable section
variable {K : ℕ} {A B : Square K} {S : Finset (Fin K)} {c : ℝ}

private theorem bad_pivot (hc : 0 < c) (h : ¬Controls B S (c/4)) :
    ∃ (m : Fin K → ℂ) (j : Fin K),
      (∀ i ∈ S, m i = 0) ∧ (∀ i, ‖m i‖ ≤ ‖m j‖) ∧ 0 < ‖m j‖ ∧
      ∀ i, ‖(B *ᵥ m) i‖ < c/4 * ‖m j‖ := by
  unfold Controls at h
  push Not at h
  obtain ⟨m,hm,i,hi⟩ := h
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun k => ‖m k‖) ⟨i,mem_univ _⟩
  have hmax (l) : ‖m l‖ ≤ ‖m j‖ := hj l (mem_univ _)
  have hs (l) := (hi l).trans_le (mul_le_mul_of_nonneg_left (hmax i) (by positivity))
  exact ⟨m,j,hm,hmax,pos_of_mul_pos_right ((norm_nonneg _).trans_lt (hs i)) (by positivity),hs⟩

/-- A matrix change of rank at most one. Its size is unrestricted. -/
def rankOne (A : Square K) (u v : Fin K → ℂ) : Square K :=
  Matrix.of fun i j => A i j + u i * v j

private theorem action (A : Square K) (u v m : Fin K → ℂ) :
    rankOne A u v *ᵥ m = A *ᵥ m + (v ⬝ᵥ m) • u := by
  funext i
  simp only [Matrix.mulVec,dotProduct,rankOne,of_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,add_mul,sum_add_distrib,sum_mul]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ => by ring)

/-- Two failed estimates after the change would give a failed estimate
before it. Eliminate the perturbation by a two-term linear combination. -/
theorem Controls.rank_one (h : Controls A S c) (hc : 0 < c) (u v : Fin K → ℂ) :
    ∃ T : Finset (Fin K), S ⊆ T ∧ T.card ≤ S.card+1 ∧ Controls (rankOne A u v) T (c/4) := by
  let B := rankOne A u v
  by_cases hb : Controls B S (c/4)
  · exact ⟨S,Subset.rfl,Nat.le_succ _,hb⟩
  obtain ⟨m,j,hm,hmax,hmj,hsmall⟩ := bad_pivot hc hb
  refine ⟨insert j S,subset_insert ..,card_insert_le ..,?_⟩
  by_contra hn
  obtain ⟨n,l,hn₀,_,hnl,hsmall'⟩ := bad_pivot hc hn
  have hnj : n j = 0 := hn₀ j (mem_insert_self ..)
  let s := v ⬝ᵥ m
  let t := v ⬝ᵥ n
  have hs : s ≠ 0 := by
    intro he
    obtain ⟨i,hi⟩ := h m hm j
    have hh := hsmall i
    rw [show B = rankOne A u v from rfl,action,show v ⬝ᵥ m = 0 from he,zero_smul,add_zero] at hh
    linarith only [hi,hh,mul_pos hc hmj]
  let z := s • n - t • m
  have hz (i) (hi : i ∈ S) : z i = 0 := by
    simp only [z,Pi.sub_apply,Pi.smul_apply,hn₀ i (mem_insert_of_mem hi),hm i hi,smul_zero,sub_zero]
  have he : A *ᵥ z = s • (B *ᵥ n) - t • (B *ᵥ m) := by
    unfold z B
    rw [mulVec_sub,mulVec_smul,mulVec_smul,action,action,smul_add,smul_add,
      smul_smul,smul_smul,show s*(v ⬝ᵥ n) = t*(v ⬝ᵥ m) from mul_comm s t,add_sub_add_right_eq_sub]
  let p := ‖s‖*‖n l‖
  let r := ‖t‖*‖m j‖
  have bound (b : Fin K) : c * ‖z b‖ ≤ c/4*(p+r) := by
    obtain ⟨i,hi⟩ := h z hz b
    rw [he,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at hi
    apply (hi.trans (norm_sub_le _ _)).trans
    rw [norm_mul,norm_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hsmall' i).le (norm_nonneg s))
      (mul_le_mul_of_nonneg_left (hsmall i).le (norm_nonneg t))).trans_eq (by dsimp only [p,r]; ring)
  have hr := bound j
  have hzr : ‖z j‖ = r := by simp [z,hnj,r]
  rw [hzr] at hr
  have hl : p-r ≤ ‖z l‖ := by
    have hle := norm_sub_norm_le (s*n l) (t*m l)
    rw [norm_mul,norm_mul] at hle
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (hmax l) (norm_nonneg t)) p).trans hle
  have hp : 0 < p := mul_pos (norm_pos_iff.mpr hs) hnl
  linarith only [hr,bound l,mul_le_mul_of_nonneg_left hl hc.le,mul_pos hc hp]

#print axioms Controls.rank_one
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse
