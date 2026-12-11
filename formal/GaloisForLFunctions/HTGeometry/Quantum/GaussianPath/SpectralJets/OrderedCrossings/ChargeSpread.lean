import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.SpectralDifferences

/-! # A uniform lower spread for every real charge on the ordered energies -/

open Finset Matrix
namespace GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
noncomputable section

/-- Sampling three parameter values detects a neighbouring charge difference
even when the reading is translated by an arbitrary real constant. -/
private theorem three_readings {a b c z δ : ℝ} (h : |δ|=|a+b-2*c|) :
    |δ|/4≤|a-z| ∨ |δ|/4≤|b-z| ∨ |δ|/4≤|c-z| := by
  by_contra! hbad
  have h₁ := abs_add_le (a-z) (b-z)
  have h₂ := abs_sub ((a-z)+(b-z)) (2*(c-z))
  rw [show a-z+(b-z)-2*(c-z)=a+b-2*c by ring,abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))] at h₂
  linarith only [h,h₁,h₂,hbad.1,hbad.2.1,hbad.2.2]

private theorem coefficient_bound {n : ℕ} (h : Fin (n+1)→ℕ) (hh : ∀ i, h i≤(2^(n+1))^2)
    (t u : ℝ) (ht : |t|≤(n+1:ℕ)*(2^(n+1):ℝ)^2+1) (hu : |u|≤1) (i : PathLabel n) :
    |pencil n (fun j => (h j:ℝ)) t u i| ≤ ((n+1:ℕ)*(2^(n+1):ℝ)^2+1)/2 := by
  have hsum : ∑ i,(h i:ℝ)≤(n+1:ℕ)*(2^(n+1):ℝ)^2 :=
    (sum_le_sum fun i (_ : i∈univ) => (show (h i:ℝ)≤(2^(n+1):ℝ)^2 by exact_mod_cast hh i)).trans_eq (by simp)
  have hnon : 0≤∑ i,(h i:ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hpos : 0≤((n+1:ℕ)*(2^(n+1):ℝ)^2+1)/2 := by positivity
  rcases i with ⟨i,a⟩|⟨i,ab⟩
  · by_cases ha : a=2
    · simp only [pencil,WithLp.ofLp_toLp,if_pos ha,abs_div,abs_neg,abs_of_pos (by norm_num : 0<(2:ℝ))]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg hnon]; linarith only [hu,hsum])
      | cast j =>
        rw [Fin.snoc_castSucc,abs_of_nonneg (Nat.cast_nonneg _)]
        exact (single_le_sum (f:=fun i => (h i:ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ j)).trans
          (by linarith only [hsum])
    · simpa [pencil,ha] using hpos
  · by_cases ha : ab=(2,2)
    · simp only [pencil,WithLp.ofLp_toLp,if_pos ha,abs_div,abs_neg,abs_of_pos (by norm_num : 0<(2:ℝ))]
      exact div_le_div_of_nonneg_right ht (by norm_num)
    · simpa [pencil,ha] using hpos

/-- Every affine reading of the sorted energy vector has an explicit
departure from its centre on a bounded box of true Pauli couplings. -/
theorem charge_spread (n : ℕ) (c : Fin (2^(n+2))→ℝ) (z : ℝ)
    (j k : Fin (2^(n+2))) (hjk : j.val+1=k.val) :
    ∃ u : PathShell n, (∀ i, |u i|≤((n+1:ℕ)*(2^(n+1):ℝ)^2+1)/2) ∧
      |c k-c j|/(16*((n+1:ℕ):ℝ)^2)≤|∑ i,c i*orderedLevels u i-z| := by
  classical
  obtain ⟨h,hh,hab⟩ := adjacent_witnesses n
  obtain ⟨t,ht,hs⟩ := hab j.val (by have := k.isLt; omega)
  let η := 1/(4*((n+1:ℕ):ℝ)^2)
  let u (s : ℝ) := pencil n (fun i => (h i:ℝ)) t s
  let g (s : ℝ) := ∑ i,c i*orderedLevels (u s) i
  have hη : 0<η := by dsimp only [η]; positivity
  have hη₁ : η≤1 := by
    apply (div_le_one (by positivity)).mpr
    have hk : 1≤((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith only [hk,mul_le_mul_of_nonneg_left hk (zero_le_one.trans hk)]
  have hcharge : g η+g (-η)-2*g 0=η*(c k-c j) := by
    calc
      _ = ∑ i,c i*(orderedLevels (u η) i+orderedLevels (u (-η)) i-2*orderedLevels (u 0) i) := by
        simp only [g,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,Finset.mul_sum]
        congr 1
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by
        have hc (i) : orderedLevels (u η) i+orderedLevels (u (-η)) i-2*orderedLevels (u 0) i =
            (if i=k then η else 0)-(if i=j then η else 0) := by
          simpa only [hjk,Fin.val_inj] using hs i
        simp only [hc,mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
        ring
  have H := three_readings (z:=z) (congrArg abs hcharge.symm)
  rw [abs_mul,abs_of_pos hη] at H
  have he : |c k-c j|/(16*((n+1:ℕ):ℝ)^2)=η*|c k-c j|/4 := by dsimp only [η]; ring
  rw [he]
  have cert (s : ℝ) (hs : |s|≤1) (hreading : η*|c k-c j|/4≤|g s-z|) :
      ∃ v : PathShell n, (∀ i, |v i|≤((n+1:ℕ)*(2^(n+1):ℝ)^2+1)/2) ∧
        η*|c k-c j|/4≤|∑ i,c i*orderedLevels v i-z| :=
    ⟨u s,coefficient_bound h (fun i => (hh i).2) t s ht hs,hreading⟩
  rcases H with H|H|H
  · exact cert η (by rwa [abs_of_pos hη]) H
  · exact cert (-η) (by rwa [abs_neg,abs_of_pos hη]) H
  · exact cert 0 (by norm_num) H

#print axioms charge_spread
end
end GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
