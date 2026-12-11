import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.SortedForests.FineGrid
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Onsite
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.FirstWaitLaw

/-! # A fine catalogue for every physical scaled spectrum -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.SortedForests
noncomputable section
open PrescribedTimes Real MeasureTheory Finset Filter Set
open Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
open scoped Classical Matrix.Norms.L2Operator

/-- All labels and times in a bounded box share one fine catalogue. -/
theorem shell_grid (n B : ℕ) :
    let p := Fintype.card (PrefixIndex n)
    let D := 2^(n+2)
    let L := 1024*D*(p+1)*(B+1)
    ∃ G : Finset (Bits (n+2)→ℝ), G.card ≤ D*(2*B*L+1)^(p+1) ∧
      ∀ u : PathShell n, (∀ i, |u i| ≤ (B:ℝ)) → ∀ t : ℝ, |t/(2*π)| ≤ B →
        let H : selfAdjoint (Matrix (Bits (n+2)) (Bits (n+2)) ℂ) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
        let E := H.2.isHermitian.eigenvalues
        ∀ a, ∃ z∈G, ∀ j, |t/(2*π)*(E a-E j)-z j| ≤ 1/(256*(D:ℝ)) := by
  intro p D L
  let E (x : PrefixIndex n→ℝ) := (prefixGenerator n x).2.isHermitian.eigenvalues
  let g (x : PrefixIndex n→ℝ) (a j : Bits (n+2)) := E x a-E x j
  have he (x y : PrefixIndex n→ℝ) {δ : ℝ} (h : ∀ i, |x i-y i| ≤ δ) (j) : |E x j-E y j| ≤ p*δ :=
    (ordered_displacement (prefixGenerator n x).2.isHermitian (prefixGenerator n y).2.isHermitian j).trans
      (numberedGenerator_box x y h)
  have hg (x y : PrefixIndex n→ℝ) (δ : ℝ) (_ : 0 ≤ δ) (h : ∀ i, |x i-y i| ≤ δ) (a j) :
      |g x a j-g y a j| ≤ 2*p*δ := by
    have ht : |(E x a-E y a)-(E x j-E y j)| ≤ |E x a-E y a|+|E x j-E y j| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (E x a-E y a) (-(E x j-E y j))
    have hh : g x a j-g y a j=(E x a-E y a)-(E x j-E y j) := by dsimp [g]; ring
    rw [hh]
    linarith only [ht,he x y h a,he x y h j]
  have hzero : E 0=0 := (prefixGenerator n 0).2.isHermitian.eigenvalues_eq_zero_iff.mpr
    (by simp [prefixGenerator,numberedGenerator])
  have hb (x : PrefixIndex n→ℝ) (h : ∀ i, |x i| ≤ (B:ℝ)) (a j) : |g x a j| ≤ 2*p*B := by
    simpa only [g,hzero,Pi.zero_apply,sub_zero] using hg x 0 B (Nat.cast_nonneg B)
      (fun i => by simpa only [Pi.zero_apply,sub_zero] using h i) a j
  obtain ⟨G,hG,hcover⟩ := fine_grid g B D (by dsimp only [D]; positivity) hb hg
  refine ⟨G,?_,?_⟩
  · have hd : Fintype.card (Bits (n+2))=D := by
      change Fintype.card (Fin (n+2) → Bool)=_
      rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    rw [hd] at hG
    exact hG
  · intro u hu t ht H energy a
    let x := fun i => u (pathCoeffEquiv n i)
    have hH : prefixGenerator n x=H := Subtype.ext (numberedGenerator_shell u)
    have hE (j) : E x j=energy j := by dsimp only [E]; rw [hH]
    obtain ⟨z,hz,h⟩ := hcover x (fun i => hu _) _ ht a
    exact ⟨z,hz,fun j => by simpa only [g,hE] using h j⟩

/-- Chosen before drawing the disorder, these finite sets cover every anchor at every
date in each horizon on all sufficiently long physical prefixes. -/
theorem gaussian_fine_spectra :
    ∃ G : (n T : ℕ) → Finset (Bits (n+2)→ℝ),
      (∀ n T, let B := max (n+2) T
        let p := Fintype.card (PrefixIndex n)
        let D := 2^(n+2)
        let L := 1024*D*(p+1)*(B+1)
        (G n T).card ≤ D*(2*B*L+1)^(p+1)) ∧
      ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
        let u := pathPauliDisorderShell ω n
        let H : selfAdjoint (Matrix (Bits (n+2)) (Bits (n+2)) ℂ) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
        let E := H.2.isHermitian.eigenvalues
        ∀ T : ℕ, ∀ t : ℝ, |t/(2*π)| ≤ T → ∀ a, ∃ z∈G n T, ∀ j,
          |t/(2*π)*(E a-E j)-z j| ≤ 1/(256*((2^(n+2):ℕ):ℝ)) := by
  choose G hG hg using fun n T => shell_grid n (max (n+2) T)
  refine ⟨G,hG,?_⟩
  obtain ⟨_,B,_,_,hmass⟩ := gaussian_path_eventual_coefficient_mass
  obtain ⟨m,hm⟩ := exists_nat_gt B
  filter_upwards [hmass] with ω hω
  filter_upwards [hω,eventually_ge_atTop m] with n hn hmn
  intro u H E T t ht a
  apply hg n T u _ t (ht.trans (by exact_mod_cast le_max_right (n+2) T)) a
  intro l
  have hBN : B ≤ (n+2:ℕ) := hm.le.trans (by exact_mod_cast (by omega : m ≤ n+2))
  have hupper := mul_le_mul_of_nonneg_right hBN (Nat.cast_nonneg (n+2))
  have hnorm : ‖u‖ ≤ (n+2:ℕ) := by nlinarith only [hn.2,hupper,norm_nonneg u,Nat.cast_nonneg (α:=ℝ) (n+2)]
  exact (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u l : |u l| ≤ ‖u‖).trans
    (hnorm.trans (by exact_mod_cast le_max_left (n+2) T))

#print axioms gaussian_fine_spectra
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.SortedForests
