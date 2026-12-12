import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Box
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Price

/-! # Explicit entry and strip bounds for the pruned spectrum -/

namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
noncomputable section

private theorem labels_le (K : ℕ) : Fintype.card (ChainLabel K) ≤ (2^K)^2 := by
  have h := Fintype.card_le_of_injective (fun v : ChainLabel K => v.val) Subtype.val_injective
  simp only [Fintype.card_fun,Fintype.card_option,Fintype.card_fin] at h
  have he : (4:ℕ)^K = (2^K)^2 := by
    change (2^2)^K = (2^K)^2
    rw [←pow_mul,←pow_mul,Nat.mul_comm 2]
  exact h.trans_eq he

/-- The cleared entries, including the denominator row, cost O(KD)
powers of D throughout the coupling box of radius D². -/
theorem column_price {K L : ℕ} (hK : 3 ≤ K) (hL : L ≤ K) :
    let D := 2^K
    Cap D (columnCap K L ((D:ℝ)^2)) (64*K*D) := by
  intro D
  have hd : 4 ≤ D := (by norm_num : 4 ≤ 2^2).trans
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 2 ≤ K))
  have hD : 2 ≤ D := by omega
  have h₁ := Cap.one D
  have h₂ : Cap D 2 1 := Cap.single zero_le_two (by exact_mod_cast hD)
  have h₃ : Cap D 3 1 := Cap.single (by norm_num) (by exact_mod_cast (show 3 ≤ D by omega))
  have h₄ : Cap D 4 1 := Cap.single (by norm_num) (by exact_mod_cast hd)
  have hdim : Cap D D 1 := Cap.single (Nat.cast_nonneg _) le_rfl
  have hl : Cap D L 1 := Cap.single (Nat.cast_nonneg _) (by
    exact_mod_cast hL.trans (Nat.lt_two_pow_self (n := K)).le)
  have hnum : Cap D (Fintype.card (ChainLabel K)) 2 :=
    ⟨Nat.cast_nonneg _,by exact_mod_cast labels_le K⟩
  let R := pathBoxRadius K ((D:ℝ)^2) + L + 3
  have ht := hdim.pow 2
  have hr : Cap D R 13 :=
    ((ht.add ((hdim.add h₁ hD).mul (hnum.mul ht)) hD).add hl hD).add h₃ hD
  have hp : Cap D (pencilCap K R) (D+16*D) :=
    (Cap.factorial D).mul (((hnum.add h₁ hD).mul hr).pow D)
  have hm := (hr.mul ((h₂.add (h₄.mul hl) hD).pow L)).mul (hp.pow (2*L))
  apply hm.mono (by omega)
  have hh : K ≤ K*D := Nat.le_mul_of_pos_right _ (by omega)
  have hl' := Nat.mul_le_mul_left D hL
  change 13+4*L+(D+16*D)*(2*L) ≤ 64*K*D
  linarith only [hK,hL,hh,hl']

/-- The algebraic line count has logarithm O(D log D). -/
theorem strip_price {D L n : ℕ} (h : 16 ≤ D) (hl : L ≤ D) (hn : n ≤ D^(4*D)) :
    Cap D (modeStripPrice D L n) (48*D) := by
  have hD : 2 ≤ D := by omega
  have hd : Cap D D 1 := Cap.single (Nat.cast_nonneg _) le_rfl
  have hL : Cap D L 1 := Cap.single (Nat.cast_nonneg _) (by exact_mod_cast hl)
  have h₁ := Cap.one D
  have h₂ : Cap D 2 1 := Cap.single zero_le_two (by exact_mod_cast hD)
  have h₃ : Cap D 16 1 := Cap.single (by norm_num) (by exact_mod_cast h)
  have hN : Cap D n (4*D) := ⟨Nat.cast_nonneg _,by exact_mod_cast hn⟩
  have hb := (h₂.mul hL).mul hd
  have hA := hd.mul (hb.add (h₂.mul hd) hD)
  have hB := ((hd.add ((h₂.mul hd).mul hd) hD).add h₁ hD).pow D
  have hC := ((h₁.add (h₁.add hb hD) hD).add (hd.mul hb) hD).add h₁ hD
  have hI := (hA.add (h₂.mul (hB.mul hC)) hD).add h₁ hD
  have hP := (((h₃.mul hN).mul hd).mul hL).mul hI
  simp only [modeStripPrice,jetLineIntervals,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  exact hP.mono (by omega) (by omega)

#print axioms column_price
#print axioms strip_price
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
