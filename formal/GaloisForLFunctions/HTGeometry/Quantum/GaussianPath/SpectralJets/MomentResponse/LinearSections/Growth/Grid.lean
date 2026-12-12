import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Growth.Roots

/-! # A grid near the beginning of an extrapolation line

Exclude at most one mesh point per root. The depth threshold has
a fixed exponential base independent of the degree. -/

open Polynomial Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Growth
noncomputable section
variable {K d m : ℕ} {L A B : ℝ}

def depth (m : ℕ) (A B : ℝ) : ℝ := A^(m+1) / (4^(m+1)*B^m)

theorem depth_pos (m : ℕ) (ha : 0 < A) (hb : 0 < B) : 0 < depth m A B := by
  unfold depth
  positivity

private theorem small (p : ℂ[X]) (hd : p.natDegree ≤ d) (hL : 1 ≤ L) (ha : 0 < A)
    (hb : 0 < B) (h₁ : A^d ≤ ‖p.eval 1‖) (h₂ : ∀ z : ℂ, ‖z-1‖ = 2*L+4 → ‖p.eval z‖ ≤ B^d)
    {t : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 1) (he : ‖p.eval (t:ℂ)‖ < depth m A B ^ d) :
    ∃ a ∈ p.roots, |t-a.re| * L^m < 1 := by
  by_contra! h
  have hnear (a) (hh : a ∈ p.roots) : 1 ≤ ‖(t:ℂ)-a‖ * L^m :=
    (h a hh).trans (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm ((t:ℂ)-a))
      (pow_nonneg (zero_le_one.trans hL) _))
  have h₃ := (pow_le_pow_left₀ (by positivity) h₁ (m+1)).trans (growth p hL ht hnear _ h₂)
  have h₄ : (4^(m+1):ℝ)^p.natDegree ≤ (4^(m+1))^d :=
    pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hd
  apply he.not_ge
  rw [depth,div_pow,div_le_iff₀ (by positivity),mul_pow,
    show (A^(m+1))^d=(A^d)^(m+1) by rw [←pow_mul,←pow_mul,mul_comm],
    show (B^m)^d=(B^d)^m by rw [←pow_mul,←pow_mul,mul_comm],
    mul_left_comm,←mul_assoc]
  exact h₃.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₄ (norm_nonneg _)) (by positivity))

def mesh (K j : ℕ) : ℝ := (j:ℝ)/(K:ℝ)^26

theorem mesh_bounds (hK : 1 ≤ K) {j : ℕ} (hj : j < K^5) :
    mesh K j ∈ Set.Icc (0:ℝ) (1/(K:ℝ)^21) := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  refine ⟨by unfold mesh; positivity,?_⟩
  have hh : (j:ℝ) ≤ (K:ℝ)^5 := by exact_mod_cast hj.le
  apply (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ (K:ℝ)^26)).trans_eq
  rw [show 26 = 5+21 by norm_num,pow_add]
  field_simp

private theorem one_point (hK : 1 ≤ K) (hL : 2*(K:ℝ)^26 ≤ L^m) (a : ℝ) :
    ((range (K^5)).filter fun j => |mesh K j-a| * L^m < 1).card ≤ 1 := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have h (j) (hj : |mesh K j-a| * L^m < 1) : |(j:ℝ)-a*K^26| < 1/2 := by
    have hh := (mul_le_mul_of_nonneg_left hL (abs_nonneg (mesh K j-a))).trans_lt hj
    have he : |mesh K j-a| * (K:ℝ)^26 = |(j:ℝ)-a*K^26| := by
      have eh : (j:ℝ)-a*K^26 = (mesh K j-a)*K^26 := by
        rw [mesh,sub_mul,div_mul_cancel₀ _ (by positivity)]
      rw [eh,abs_mul,abs_of_pos (by positivity : 0 < (K:ℝ)^26)]
    linarith only [hh,he]
  apply card_le_one.mpr
  intro i hi j hj
  have hi' := abs_lt.mp (h i (mem_filter.mp hi).2)
  have hj' := abs_lt.mp (h j (mem_filter.mp hj).2)
  have h₁ : (i:ℝ) < (j:ℝ)+1 := by linarith only [hi'.2,hj'.1]
  have h₂ : (j:ℝ) < (i:ℝ)+1 := by linarith only [hj'.2,hi'.1]
  have : i < j+1 := by exact_mod_cast h₁
  have : j < i+1 := by exact_mod_cast h₂
  omega

theorem grid (hK : 1 ≤ K) (hL : 1 ≤ L) (hs : 2*(K:ℝ)^26 ≤ L^m)
    (p : ℂ[X]) (hd : p.natDegree ≤ d) (ha : 0 < A) (hb : 0 < B)
    (h₁ : A^d ≤ ‖p.eval 1‖) (h₂ : ∀ z : ℂ, ‖z-1‖ = 2*L+4 → ‖p.eval z‖ ≤ B^d) :
    ((range (K^5)).filter fun j => ‖p.eval ((-mesh K j:ℝ):ℂ)‖ < depth m A B ^ d).card ≤ d := by
  classical
  let f (a : ℂ) := (range (K^5)).filter fun j => |mesh K j-(-a.re)| * L^m < 1
  have hc := card_biUnion_le_card_mul p.roots.toFinset f 1 (fun a _ => one_point hK hs (-a.re))
  rw [mul_one] at hc
  apply le_trans _ (hc.trans (p.roots.toFinset_card_le.trans (p.card_roots'.trans hd)))
  apply card_le_card
  intro j hj
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  have ht := mesh_bounds hK (mem_range.mp hj)
  have ht' : -mesh K j ∈ Set.Icc (-1:ℝ) 1 := ⟨neg_le_neg (ht.2.trans
    (div_le_self zero_le_one (one_le_pow₀ (by exact_mod_cast hK)))),(neg_nonpos.mpr ht.1).trans zero_le_one⟩
  obtain ⟨a,ha',hh⟩ := small p hd hL ha hb h₁ h₂ ht' he
  rw [show -mesh K j-a.re = -(mesh K j-(-a.re)) by ring,abs_neg] at hh
  exact mem_biUnion.mpr ⟨a,Multiset.mem_toFinset.mpr ha',mem_filter.mpr ⟨hj,hh⟩⟩

#print axioms grid

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Growth
