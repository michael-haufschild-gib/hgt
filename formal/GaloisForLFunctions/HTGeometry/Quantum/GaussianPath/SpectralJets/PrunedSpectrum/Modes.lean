import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Probability
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.JointHaar

/-! # Counting nearly resonant projective harmonics -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
noncomputable section
open BoundaryField
variable {I : Type} [Fintype I] [DecidableEq I] {K D M : ℕ} {E : I → ℝ}

private theorem height_lift {r : I} {m : {i // i ≠ r} → ℤ} (hd : Fintype.card I = D)
    (hm : ∀ j, (m j).natAbs ≤ M) (j : I) : (liftPacket r m j).natAbs ≤ D*M := by
  have hD : 0 < D := hd ▸ Fintype.card_pos_iff.mpr ⟨r⟩
  by_cases he : j = r
  · subst j
    have hh : |∑ i, m i| ≤ ((D*M:ℕ):ℤ) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      have hsum := Finset.sum_le_sum (s := Finset.univ)
        (show ∀ i ∈ Finset.univ, |m i| ≤ (M:ℤ) from fun i _ => by
          rw [← Int.natCast_natAbs]
          exact_mod_cast hm i)
      apply hsum.trans
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Int.natCast_mul]
      have hc : Fintype.card {i // i ≠ r} ≤ D := (Fintype.card_subtype_le _).trans_eq hd
      exact_mod_cast Nat.mul_le_mul_right M hc
    rw [liftPacket,dif_pos rfl]
    rw [← Int.natCast_natAbs] at hh
    omega
  rw [liftPacket,dif_neg he]
  exact (hm ⟨j,he⟩).trans (Nat.le_mul_of_pos_left _ hD)

def frequency (E : I → ℝ) (r : I) (m : {i // i ≠ r} → ℤ) : ℝ :=
  finiteTorusCharacterDetuning m (projectiveFrequency (fun j => -E j) r)

theorem frequency_eq (E : I → ℝ) (r : I) (m : {i // i ≠ r} → ℤ) :
    frequency E r m = -∑ j, (liftPacket r m j : ℝ)*E j := by
  rw [frequency,←lift_energy]
  simp only [mul_neg,Finset.sum_neg_distrib]

/-- In a strip of width smaller than the separation margin, a harmonic
is determined by its balanced lift on the deleted coordinates. This holds
at any strip centre, including a centre chosen from the spectrum. -/
theorem strip_count (h : Separated K D E) (hd : Fintype.card I = D)
    (r : I) (A : Finset ({i // i ≠ r} → ℤ)) (hA : ∀ m ∈ A, ∀ j, (m j).natAbs ≤ M)
    (hM : 2*(D*M) ≤ D^K)
    (hnear : ∀ m ∈ A, ∀ n ∈ A, |frequency E r m - frequency E r n| < margin K D) :
    A.card ≤ (2*(D*M)+1)^(D/(4*K)) := by
  classical
  obtain ⟨S,hS,hsep⟩ := h
  let H := D*M
  let B : Finset (S → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(H:ℤ)) (H:ℤ)
  let f := fun (m : {i // i ≠ r} → ℤ) (j : S) => liftPacket r m j.val
  have hm : Set.MapsTo f (↑A) (↑B) := by
    intro m hmem
    apply Fintype.mem_piFinset.mpr
    intro j
    rw [Finset.mem_Icc]
    have hh : (f m j).natAbs ≤ H := height_lift hd (hA m hmem) _
    omega
  have hi : Set.InjOn f (↑A) := by
    intro m hm' n hn he
    let q := fun j => liftPacket r m j - liftPacket r n j
    have hq : q = 0 := by
      by_contra hne
      have hz (j) (hj : j ∈ S) : q j = 0 := sub_eq_zero.mpr (congrFun he ⟨j,hj⟩)
      have hb : ∑ j, q j = 0 := by simp only [q,sum_sub_distrib,lift_sum,sub_zero]
      have ht (j) : (q j).natAbs ≤ D^K := by
        have h₁ := height_lift hd (hA m hm') j
        have h₂ := height_lift hd (hA n hn) j
        exact (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add h₁ h₂).trans (by rwa [←two_mul]))
      have hh := hsep q hne hz hb ht
      have hsmall := hnear m hm' n hn
      rw [frequency_eq,frequency_eq,neg_sub_neg,abs_sub_comm] at hsmall
      simp only [q,Int.cast_sub,sub_mul,Finset.sum_sub_distrib] at hh
      exact hsmall.not_ge hh
    funext j
    have h' : liftPacket r m j.val - liftPacket r n j.val = 0 := congrFun hq j.val
    simpa only [lift_off_anchor] using sub_eq_zero.mp h'
  apply (Finset.card_le_card_of_injOn f hm hi).trans
  rw [show B.card = (2*H+1)^S.card by
    simp only [B,Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_coe,Int.card_Icc]
    congr 1
    omega]
  exact Nat.pow_le_pow_right (by omega) hS

/-- The cutoff grows linearly in D. The exceptional restrictions
therefore cost at most three quarters of a bit per level. -/
theorem near_count (h : Separated K D E) (hd : Fintype.card I = D)
    (hdim : D = 2^K) (hK : 20 ≤ K) (r : I) (A : Finset ({i // i ≠ r} → ℤ))
    (hA : ∀ m ∈ A, ∀ j, (m j).natAbs ≤ 204800*D) :
    (A.filter fun m => |frequency E r m| < margin K D / 2).card ≤ 2^(D-2) := by
  have hD : 409601 ≤ D := by
    rw [hdim]
    exact (by norm_num : 409601 ≤ 2^20).trans (Nat.pow_le_pow_right (by norm_num) hK)
  let M := 204800*D
  have hprice : 2*(D*M)+1 ≤ D^3 := by
    have hbig := Nat.mul_le_mul_left (D^2) hD
    have h1 : 1 ≤ D^2 := Nat.one_le_pow _ _ (by omega)
    dsimp only [M]
    linarith only [hbig,h1]
  have hM : 2*(D*M) ≤ D^K := (Nat.le_succ _).trans
    (hprice.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  apply (strip_count h hd r _ (fun m hm => hA m (mem_filter.mp hm).1) hM ?_).trans
  · apply (Nat.pow_le_pow_left hprice _).trans
    have he : D^3 = 2^(K*3) := by rw [pow_mul,←hdim]
    rw [he,←pow_mul]
    apply Nat.pow_le_pow_right (by norm_num)
    apply Nat.le_sub_of_add_le
    have hh := Nat.mul_div_le D (4*K)
    linarith only [hD,hh]
  · intro m hm n hn
    obtain ⟨hm₁,hm₂⟩ := abs_lt.mp (mem_filter.mp hm).2
    obtain ⟨hn₁,hn₂⟩ := abs_lt.mp (mem_filter.mp hn).2
    exact abs_lt.mpr ⟨by linarith only [hm₁,hn₂],by linarith only [hm₂,hn₁]⟩

#print axioms near_count
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
