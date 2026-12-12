import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Detour.Probe

/-! # A nonsingular test for avoided crossings -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Pin coordinate i in row j. If the two labels differ, replace row i
by the unscaled perturbation, which survives as the coupling tends to zero. -/
def border (A B : Matrix J J ℂ) (μ : ℂ) (i j : J) : Matrix J J ℂ :=
  Matrix.of fun k l => if k = j then (Pi.single i (1:ℂ) : J → ℂ) l
    else if k = i then B k l else (A - μ • (1 : Matrix J J ℂ)) k l

theorem border_apply (A B : Matrix J J ℂ) (μ : ℂ) (i j : J) (v : J → ℂ) (k : J) :
    (border A B μ i j *ᵥ v) k =
      if k=j then v i else if k=i then (B *ᵥ v) k else (A *ᵥ v) k - μ * v k := by
  by_cases h : k=j
  · subst k
    simp only [border,mulVec,of_apply,if_true,single_dotProduct,one_mul]
  by_cases hi : k=i
  · simp only [border,mulVec,of_apply,if_neg h,if_pos hi]
  rw [if_neg h,if_neg hi]
  have he : (border A B μ i j *ᵥ v) k =
      ((A - μ • (1 : Matrix J J ℂ)) *ᵥ v) k := by
    simp only [border,mulVec,of_apply,if_neg h,if_neg hi]
  rw [he,sub_mulVec,smul_mulVec,one_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

/-- At a diagonal doublet, the missing pivot is exactly the transition
matrix element between the two degenerate levels. -/
theorem border_det {d : J → ℂ} {B : Matrix J J ℂ} {μ : ℂ} {i j : J}
    (hsep : ∀ k, k ≠ i → k ≠ j → d k ≠ μ) (hc : i ≠ j → B i j ≠ 0) :
    (border (diagonal d) B μ i j).det ≠ 0 := by
  intro hz
  obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hr (k) := (border_apply _ _ _ _ _ v k).symm.trans (congrFun h k)
  have hi : v i = 0 := by simpa only [if_true,Pi.zero_apply] using hr j
  have ha (k) (hne : k ≠ j) : v k = 0 := by
    by_cases he : k=i
    · exact he.symm ▸ hi
    have heq := hr k
    rw [if_neg hne,if_neg he,mulVec_diagonal,←sub_mul,Pi.zero_apply] at heq
    exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr (hsep k he hne))
  apply hv
  funext k
  by_cases hkj : k=j
  · subst k
    by_cases hij : i=j
    · exact hij ▸ hi
    have he := hr i
    rw [if_neg hij,if_pos rfl,Pi.zero_apply] at he
    change ∑ k, B i k * v k = 0 at he
    rw [sum_eq_single j (fun k _ hne => by rw [ha k hne,mul_zero]) (by simp)] at he
    exact (mul_eq_zero.mp he).resolve_left (hc hij)
  exact ha k hkj

/-- The bordered determinant excludes every collision at μ away from
zero mixing. This also applies to a spectator level by taking j=i. -/
theorem unique_of_border {d : J → ℂ} {B : Matrix J J ℂ} {g : ℂ} (hg : g ≠ 0)
    (hA : (diagonal d + g • B).IsHermitian) {μ : ℝ} {i j : J}
    (hd : (border (diagonal d + g • B) B μ i j).det ≠ 0)
    {a b : J} (ha : hA.eigenvalues a = μ) (hb : hA.eigenvalues b = μ) : a=b := by
  refine unique_label hA i μ ?_ ha hb
  intro v he hv
  have hB : (B *ᵥ v) i = 0 := by
    have h := congrFun he i
    rw [add_mulVec,smul_mulVec,Pi.add_apply,mulVec_diagonal,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,hv,mul_zero,mul_zero,zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left hg
  apply Matrix.eq_zero_of_mulVec_eq_zero hd
  funext k
  rw [border_apply,he,Pi.smul_apply,smul_eq_mul,sub_self,Pi.zero_apply,hv]
  split_ifs with _ hi
  · rfl
  · exact hi.symm ▸ hB
  · rfl

#print axioms unique_of_border
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
