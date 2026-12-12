import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Modes
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Length

/-! # A subexponential number of slow modes at fixed resolution -/

open Filter Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.FixedResolution
noncomputable section
open BoundaryField
open private height_lift from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Modes

variable {I : Type} [Fintype I] [DecidableEq I] {K D M : ℕ} {E : I → ℝ}

def band (I : Type) [Fintype I] [DecidableEq I] (M : ℕ) :=
  Fintype.piFinset fun _ : I => Finset.Icc (-(M:ℤ)) (M:ℤ)

theorem card_band : (band I M).card = (2*M+1)^Fintype.card I := by
  rw [band,Fintype.card_piFinset,prod_const,card_univ]
  congr 1
  rw [Int.card_Icc]
  omega

theorem height {m : I → ℤ} (h : m ∈ band I M) (i : I) : (m i).natAbs ≤ M := by
  have h' := mem_Icc.mp (Fintype.mem_piFinset.mp h i)
  omega

def slow (E : I → ℝ) (r : I) (K D M : ℕ) :=
  (band {i // i ≠ r} M).filter fun m => |frequency E r m| < margin K D / 2

/-- Anchor outside the exceptional set. Then the value at every deleted
index costs only one ordinary digit, even though the anchor itself can
have height of order DM. -/
theorem retained_anchor (h : Separated K D E) (hd : Fintype.card I = D)
    (hK : 2 ≤ K) (hD : 0 < D) :
    ∃ r : I, ∀ M : ℕ, 2*(D*M) ≤ D^K →
      (slow E r K D M).card ≤ (2*M+1)^(D/(4*K)) := by
  classical
  obtain ⟨S,hS,hs⟩ := h
  have hlt : S.card < (univ : Finset I).card := by
    rw [card_univ,hd]
    exact hS.trans_lt (Nat.div_lt_self hD (by omega))
  obtain ⟨r,_,hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨r,fun M hM => ?_⟩
  let f (m : {i // i ≠ r} → ℤ) (j : S) : ℤ := liftPacket r m j
  have hmap : Set.MapsTo f (↑(slow E r K D M)) (↑(band S M)) := by
    intro m hm
    refine Fintype.mem_piFinset.mpr (fun j => ?_)
    have hj : j.val ≠ r := ne_of_mem_of_not_mem j.property hr
    change liftPacket r m j.val ∈ Finset.Icc (-(M:ℤ)) (M:ℤ)
    rw [liftPacket,dif_neg hj]
    exact Fintype.mem_piFinset.mp (mem_filter.mp hm).1 _
  have hi : Set.InjOn f (↑(slow E r K D M)) := by
    intro m hm n hn he
    obtain ⟨hm₁,hm₂⟩ := mem_filter.mp hm
    obtain ⟨hn₁,hn₂⟩ := mem_filter.mp hn
    let q := fun i => liftPacket r m i - liftPacket r n i
    have hq : q = 0 := by
      by_contra hne
      have hz (i) (hi : i ∈ S) : q i = 0 := sub_eq_zero.mpr (congrFun he ⟨i,hi⟩)
      have hb : ∑ i, q i = 0 := by simp only [q,sum_sub_distrib,lift_sum,sub_zero]
      have ht (i) : (q i).natAbs ≤ D^K := by
        apply (Int.natAbs_sub_le _ _).trans
        exact (Nat.add_le_add (height_lift hd (height hm₁) i)
          (height_lift hd (height hn₁) i)).trans (by rwa [←two_mul])
      have hh := hs q hne hz hb ht
      simp only [q,Int.cast_sub,sub_mul,sum_sub_distrib] at hh
      rw [frequency_eq,abs_neg] at hm₂ hn₂
      obtain ⟨hm₃,hm₄⟩ := abs_lt.mp hm₂
      obtain ⟨hn₃,hn₄⟩ := abs_lt.mp hn₂
      apply hh.not_gt
      rw [abs_lt]
      constructor <;> linarith only [hm₃,hm₄,hn₃,hn₄]
    funext i
    have hi : liftPacket r m i.val - liftPacket r n i.val = 0 := congrFun hq i.val
    simpa only [lift_off_anchor] using sub_eq_zero.mp hi
  apply (card_le_card_of_injOn f hmap hi).trans
  rw [card_band,Fintype.card_coe]
  exact Nat.pow_le_pow_right (by omega) hS

theorem eventual_slow_price (M : ℕ) {b : ℝ} (hb : 1 < b) :
    ∀ᶠ K : ℕ in atTop,
      let D : ℕ := 2^K
      2*(D*M) ≤ D^K ∧ M ≤ 204800*D ∧
      ((2*M+1:ℝ)^(D/(4*K)) + 2) ≤ b^(D-1) := by
  obtain ⟨N,hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hb).eventually
    (eventually_ge_atTop (3*(2*M+1:ℝ)))).exists
  filter_upwards [eventually_ge_atTop (2*N+2*M+2)] with K hK
  intro D
  have hD : K < D := Nat.lt_two_pow_self
  have hM : 2*(D*M) ≤ D^K := by
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < D) (by omega : 2 ≤ K))
    rw [pow_two,mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨hM,by omega,?_⟩
  let r := D/(4*K)
  have hr : N*(r+1) ≤ D-1 := by
    have h := Nat.mul_div_le D (4*K)
    have he := Nat.mul_le_mul_right r (by omega : 2*N ≤ 4*K)
    change 4*K*r ≤ D at h
    rw [mul_add,mul_one]
    linarith only [h,he,show 2*N+2 ≤ D by omega,show D-1+1=D by omega]
  have h₁ : 1 ≤ (2*M+1:ℝ) := by simp
  have h₂ : 1 ≤ (2*M+1:ℝ)^r := one_le_pow₀ h₁
  change 3*(2*M+1:ℝ) ≤ b^N at hN
  apply le_trans _ (pow_le_pow_right₀ hb.le hr)
  rw [pow_mul,pow_succ]
  have h₃ : (2*M+1:ℝ)^r ≤ (b^N)^r :=
    pow_le_pow_left₀ (by positivity) (by linarith only [h₁,hN]) _
  apply le_trans _ (mul_le_mul h₃ (by linarith only [h₁,hN] : 3 ≤ b^N)
    (by norm_num) (zero_le_one.trans (h₂.trans h₃)))
  change (2*M+1:ℝ)^r + 2 ≤ _
  linarith only [h₂]

#print axioms retained_anchor
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.FixedResolution
