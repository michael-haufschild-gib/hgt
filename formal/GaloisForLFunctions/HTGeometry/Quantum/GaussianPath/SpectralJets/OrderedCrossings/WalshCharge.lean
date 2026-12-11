import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.WalshSpectra
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.WalshMoments

/-! # Balanced charges on sorted energy levels at a simple physical spectrum -/

open Finset Matrix
namespace GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
open SpectralSorting SparseWalsh
noncomputable section

/-- One of the two quarter-unit shifts escapes the prescribed centre by
at least a quarter of the response of the chosen Walsh character. -/
theorem walsh_shift (n : ℕ) (c : Fin (2^(n+2))→ℝ) (S : Finset (Fin (n+2))) (hS : S.Nonempty) (z : ℝ) :
    ∃ u : PathShell n, let L := orderedLevels u
      (∀ l, |u l|≤(2:ℝ)^(n+2)/2) ∧
      |∑ x,c (binaryIndex (n+2) x)*zSetSign S x|/4≤|∑ i,c i*L i-z| ∧
      ∀ i j, i<j → 1/2≤L j-L i ∧ L j-L i<(2:ℝ)^(n+2) := by
  let e := binaryIndex (n+2)
  obtain ⟨p,q,hu⟩ := ordered_character_spectra n S hS
  let u := binaryShell n p q
  let M (s : ℝ) := ∑ i,c i*orderedLevels (u s) i
  let A := ∑ x,c (e x)*zSetSign S x
  have hp := hu (1/4) (by norm_num)
  have hneg := hu (-(1/4)) (by norm_num)
  have hd : M (1/4)-M (-(1/4))=A/2 := by
    dsimp only [M,A,u]
    rw [←sum_sub_distrib,sum_div]
    rw [←Equiv.sum_comp e (fun i => c i*orderedLevels (binaryShell n p q (1/4)) i-
      c i*orderedLevels (binaryShell n p q (-(1/4))) i)]
    apply sum_congr rfl
    intro x _
    rw [hp,hneg]
    simp only [e,Equiv.symm_apply_apply]
    ring
  have hread : ∃ s : ℝ, |s|≤1/4 ∧ |A|/4≤|M s-z| := by
    by_cases hh : |A|/4≤|M (1/4)-z|
    · exact ⟨1/4,by norm_num,hh⟩
    · refine ⟨-(1/4),by norm_num,?_⟩
      have ha := abs_sub (M (1/4)-z) (M (-(1/4))-z)
      rw [sub_sub_sub_cancel_right,hd,abs_div,abs_of_pos (by norm_num : 0<(2:ℝ))] at ha
      linarith only [lt_of_not_ge hh,ha]
  obtain ⟨s,hs,hh⟩ := hread
  have hs' : |s|≤1/2 := hs.trans (by norm_num)
  refine ⟨u s,binary_box p q hs',hh,fun i j hij => ?_⟩
  have hbound (k) : |s*zSetSign S ((binaryIndex (n+2)).symm k)|≤1/4 := by rwa [abs_mul,abs_zSetSign,mul_one]
  have hgap : (i.val:ℝ)+1≤j.val := by exact_mod_cast (show i.val+1≤j.val from hij)
  have hj : (j.val:ℝ)+1≤(2:ℝ)^(n+2) := by exact_mod_cast (show j.val+1≤2^(n+2) from j.isLt)
  dsimp only [u]
  rw [hu s hs' j,hu s hs' i]
  constructor <;> linarith only [hgap,hj,Nat.cast_nonneg (α:=ℝ) i.val,(abs_le.mp (hbound i)).1,
    (abs_le.mp (hbound i)).2,(abs_le.mp (hbound j)).1,(abs_le.mp (hbound j)).2]

/-- The half-unit margin holds for every balanced integer charge,
independently of both its support and the magnitudes of its entries. -/
theorem integer_charge_witness (n : ℕ) (c : Fin (2^(n+2))→ℤ) (hc : c≠0)
    (hbal : ∑ j,c j=0) (z : ℝ) :
    ∃ u : PathShell n, let L := orderedLevels u
      (∀ l, |u l|≤(2:ℝ)^(n+2)/2) ∧ 1/2≤|∑ i,(c i:ℝ)*L i-z| ∧
      ∀ i j, i<j → 1/2≤L j-L i ∧ L j-L i<(2:ℝ)^(n+2) := by
  let e := binaryIndex (n+2)
  let C := c ∘ e
  have hn : C≠0 := fun he => hc (funext fun i => by
    simpa only [C,Function.comp_apply,Equiv.apply_symm_apply,Pi.zero_apply] using congrFun he (e.symm i))
  have hb : ∑ x,C x=0 := (Equiv.sum_comp e c).trans hbal
  obtain ⟨S,hne,hmom⟩ := integer_moment C hn hb
  obtain ⟨u,hbox,hu,hgap⟩ := walsh_shift n (fun j => (c j:ℝ)) S hne z
  refine ⟨u,hbox,le_trans ?_ hu,hgap⟩
  exact (show (1:ℝ)/2=2/4 by norm_num).trans_le
    (div_le_div_of_nonneg_right hmom (by norm_num : 0≤(4:ℝ)))

/-- The same well-separated family gives a Euclidean lower bound for
arbitrary real charges, with no height or arithmetic restriction. -/
theorem real_charge_witness (n : ℕ) (c : Fin (2^(n+2))→ℝ) (hbal : ∑ j,c j=0)
    (hn : 0<∑ i,(c i)^2) (z : ℝ) :
    ∃ u : PathShell n, let L := orderedLevels u
      (∀ l, |u l|≤(2:ℝ)^(n+2)/2) ∧ Real.sqrt (∑ i,(c i)^2)/4≤|∑ i,c i*L i-z| ∧
      ∀ i j, i<j → 1/2≤L j-L i ∧ L j-L i<(2:ℝ)^(n+2) := by
  let e := binaryIndex (n+2)
  have hsq : ∑ x,(c (e x))^2=∑ i,(c i)^2 := Equiv.sum_comp e (fun i => (c i)^2)
  obtain ⟨S,hS,hm⟩ := real_moment (fun x => c (e x)) ((Equiv.sum_comp e c).trans hbal)
    (hn.trans_eq hsq.symm)
  rw [hsq] at hm
  obtain ⟨u,hbox,hu,hgap⟩ := walsh_shift n c S hS z
  have hle := Real.sqrt_le_sqrt hm
  rw [Real.sqrt_sq_eq_abs] at hle
  exact ⟨u,hbox,(div_le_div_of_nonneg_right hle (by norm_num : 0≤(4:ℝ))).trans hu,hgap⟩

#print axioms integer_charge_witness
#print axioms real_charge_witness
end
end GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
