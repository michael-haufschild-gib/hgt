import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.SpectralSorting.BinaryPhases
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.WallParity

/-! # A local Ising realization of every Walsh perturbation of dyadic energies -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
open SpectralSorting Doublets
noncomputable section

/-- The permuted binary weights go on the left endpoint and the bonds.
Only the field at q changes along the line. -/
def binaryShell (n : ℕ) (p : Equiv.Perm (Fin (n+2))) (q : Fin (n+2)) (s : ℝ) :
    PathShell n := WithLp.toLp 2 fun l => match l with
  | .inl (i,a) => if a=2 then
      (if i=0 then -(2:ℝ)^(p.symm 0).val/2 else 0) + (if i=q then s else 0) else 0
  | .inr (j,ab) => if ab=(2,2) then -(2:ℝ)^(p.symm j.succ).val/2 else 0

theorem binary_box {n : ℕ} (p : Equiv.Perm (Fin (n+2))) (q : Fin (n+2)) {s : ℝ} (hs : |s|≤1/2)
    (l : PathLabel n) : |binaryShell n p q s l|≤(2:ℝ)^(n+2)/2 := by
  have h (i : Fin (n+2)) : |-(2:ℝ)^(p.symm i).val/2|≤(2:ℝ)^(n+1)/2 := by
    rw [abs_div,abs_neg,abs_of_pos (by positivity),abs_of_pos (by norm_num : 0<(2:ℝ))]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (p.symm i).isLt))
      (by norm_num)
  have hm := one_le_pow₀ (by norm_num : 1≤(2:ℝ)) (n:=n+1)
  have he : (2:ℝ)^(n+2)=(2:ℝ)^(n+1)*2 := pow_succ _ _
  rcases l with ⟨i,a⟩|⟨j,ab⟩
  · by_cases ha : a=2
    · simp only [binaryShell,WithLp.ofLp_toLp,if_pos ha]
      refine (abs_add_le ..).trans ?_
      split_ifs <;> rw [he] <;> linarith only [h 0,hs,hm,abs_zero (α:=ℝ)]
    · simp only [binaryShell,WithLp.ofLp_toLp,if_neg ha,abs_zero]; positivity
  · by_cases hab : ab=(2,2)
    · simp only [binaryShell,WithLp.ofLp_toLp,if_pos hab,he]; linarith only [h j.succ,hm]
    · simp only [binaryShell,WithLp.ofLp_toLp,if_neg hab,abs_zero]; positivity

private theorem dyadic_reading {K : ℕ} (p : Equiv.Perm (Fin K)) (y : Fin K→Bool) :
    ∑ i, (-(2:ℝ)^(p.symm i).val/2)*(if y i then -1 else 1)=
      (Nat.ofBits (y ∘ p):ℝ)-(∑ i : Fin K, (2:ℝ)^i.val)/2 := by
  rw [←Equiv.sum_comp p (fun i => (-(2:ℝ)^(p.symm i).val/2)*(if y i then -1 else 1)),binary_sum]
  push_cast
  rw [sum_div,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Equiv.symm_apply_apply,Function.comp_apply]
  cases y (p i) <;> simp <;> ring

private theorem binary_diagonal (n : ℕ) (p : Equiv.Perm (Fin (n+2))) (q : Fin (n+2)) (s : ℝ) :
    pathHamiltonian (binaryShell n p q s)=diagonal (fun x =>
      ((Nat.ofBits (codeEquiv p x) - (∑ i : Fin (n+2), (2:ℝ)^i.val)/2 +
        s*zSetSign {q} x : ℝ):ℂ)) := by
  rw [pathHamiltonian_eq_diagonal _ (by
    rintro (⟨i,a⟩|⟨i,ab⟩) hh
    · change a≠2 at hh; simp [binaryShell,hh]
    · change ab≠(2,2) at hh; simp [binaryShell,hh])]
  apply congrArg diagonal
  funext x
  apply congrArg Complex.ofReal
  have hsign (i : Fin (n+1)) :
      zSetSign {i.castSucc,i.succ} x=(if wallCode x i.succ then -1 else 1) := by
    simp only [zSetSign,prod_insert (notMem_singleton.mpr Fin.castSucc_lt_succ.ne),prod_singleton,
      wallCode,Fin.cons_succ,walls]
    cases x i.castSucc <;> cases x i.succ <;> simp
  have h0 : zSetSign {0} x=(if wallCode x 0 then -1 else 1) := by simp [zSetSign,wallCode]
  have hr := dyadic_reading p (wallCode x)
  rw [Fin.sum_univ_succ] at hr
  change pathDiagEnergy (binaryShell n p q s) x=(Nat.ofBits (wallCode x ∘ p):ℝ)-_+_
  rw [←hr]
  simp only [pathDiagEnergy,binaryShell,WithLp.ofLp_toLp,if_true,add_mul,sum_add_distrib,ite_mul,
    zero_mul,sum_ite_eq',mem_univ,hsign,h0]
  ring

/-- Every nonconstant logical character is obtained by varying one onsite
field of an isospectral representative. The base energy label is independent
of the perturbation parameter. -/
theorem binary_character_generators (n : ℕ) (S : Finset (Fin (n+2))) (hS : S.Nonempty) :
    ∃ p : Equiv.Perm (Fin (n+2)), ∃ q : Fin (n+2), ∀ s, pathHamiltonian (binaryShell n p q s)=
      diagonal (fun x => ((Nat.ofBits (codeEquiv p x) - (∑ i : Fin (n+2),(2:ℝ)^i.val)/2 +
        s*zSetSign S (codeEquiv p x):ℝ):ℂ)) := by
  obtain ⟨p,q,hq⟩ := place_character S hS
  refine ⟨p,q,fun s => ?_⟩
  simp only [binary_diagonal,hq]

#print axioms binary_character_generators
#print axioms binary_box
end
end GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
