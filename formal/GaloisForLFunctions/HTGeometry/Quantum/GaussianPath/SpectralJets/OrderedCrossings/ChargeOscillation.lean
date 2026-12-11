import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Adjacent oscillation of a balanced spectral charge -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
noncomputable section

/-- A balanced ℓ¹-unit vector on D ordered levels has a neighbouring
jump of size at least 1/[D(D−1)]. -/
theorem balanced_jump {D : ℕ} (hD : 2≤D) (c : Fin D→ℝ) (hc : ∑ i,c i=0) (hn : ∑ i,|c i|=1) :
    ∃ j k : Fin D, j.val+1=k.val ∧ 1≤(D:ℝ)*(D-1)*|c k-c j| := by
  classical
  obtain ⟨n,he⟩ := Nat.exists_eq_add_of_le hD
  obtain rfl : D=n+2 := by omega
  let g (i : Fin (n+1)) := |c i.succ-c i.castSucc|
  obtain ⟨u,_,hu⟩ := exists_mem_eq_sup' (s:=univ) univ_nonempty g
  have hmax (i) : g i≤g u := hu ▸ le_sup' g (mem_univ i)
  have hpos : 0≤g u := abs_nonneg _
  have hpath (b : Fin (n+2)) : ∀ a : Fin (n+2), a≤b → |c b-c a|≤((b.val:ℝ)-a.val)*g u := by
    induction b using Fin.induction with
    | zero =>
      intro a ha
      have hz : a=0 := le_antisymm ha (Fin.zero_le _)
      simp [hz]
    | succ i ih =>
      intro a ha
      by_cases he : a=i.succ
      · simp [he]
      have hi : a≤i.castSucc := by
        have hl : a.val<i.succ.val := lt_of_le_of_ne ha (fun h => he (Fin.ext h))
        change a.val≤i.val
        exact Nat.lt_succ_iff.mp hl
      have htri := abs_add_le (c i.succ-c i.castSucc) (c i.castSucc-c a)
      rw [sub_add_sub_cancel] at htri
      have h₁ := hmax i
      change |c i.succ-c i.castSucc|≤g u at h₁
      simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one]
      have hprev := ih a hi
      simp only [Fin.val_castSucc] at hprev
      linarith only [htri,h₁,hprev]
  have hdiff (a b : Fin (n+2)) : |c a-c b|≤(n+1:ℕ)*g u := by
    have limit (x y : Fin (n+2)) : ((x.val:ℝ)-y.val)*g u ≤ (n+1:ℕ)*g u := by
      apply mul_le_mul_of_nonneg_right _ hpos
      have hx : x.val≤n+1 := by omega
      linarith only [Nat.cast_le (α:=ℝ).mpr hx,Nat.cast_nonneg (α:=ℝ) y.val]
    rcases le_total a b with h|h
    · rw [abs_sub_comm]; exact (hpath b a h).trans (limit b a)
    · exact (hpath a b h).trans (limit a b)
  have hnorm (a : Fin (n+2)) : |c a|≤(n+1:ℕ)*g u := by
    have hsum := (abs_sum_le_sum_abs (fun b => c a-c b) univ).trans (sum_le_sum fun b _ => hdiff a b)
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hc,sub_zero,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (n+2):0≤((n+2:ℕ):ℝ))] at hsum
    exact (mul_le_mul_iff_right₀ (by positivity : 0<((n+2:ℕ):ℝ))).mp hsum
  have hsum := sum_le_sum (s:=univ) (fun a _ => hnorm a)
  simp only [hn,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  refine ⟨u.castSucc,u.succ,rfl,?_⟩
  change 1≤((n+2:ℕ):ℝ)*(((n+2:ℕ):ℝ)-1)*g u
  calc 1 ≤ ((n+2:ℕ):ℝ)*(((n+1:ℕ):ℝ)*g u) := hsum
       _ = _ := by push_cast; ring

/-- A nonzero balanced integer charge changes by at least one across
some adjacent pair. -/
theorem integer_jump {D : ℕ} (c : Fin D→ℤ) (hc : c≠0) (hz : ∑ i,c i=0) :
    ∃ j k : Fin D, j.val+1=k.val ∧ 1≤|c k-c j| := by
  classical
  cases D with
  | zero => exact (hc (funext fun i => Fin.elim0 i)).elim
  | succ n =>
    by_contra! h
    have he (i : Fin (n+1)) : c i=c 0 := by
      induction i using Fin.induction with
      | zero => rfl
      | succ j ih =>
        have hx := h j.castSucc j.succ rfl
        have hb := abs_lt.mp hx
        omega
    simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_eq_zero,Nat.cast_eq_zero,
      Nat.succ_ne_zero,false_or] at hz
    exact hc (funext fun i => (he i).trans hz)

#print axioms balanced_jump
end
end GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
