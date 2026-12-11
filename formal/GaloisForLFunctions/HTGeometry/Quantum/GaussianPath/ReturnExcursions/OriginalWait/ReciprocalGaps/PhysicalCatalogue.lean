import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Catalogue
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.FiniteHeight
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.FirstWaitLaw

/-! # A fixed catalogue of complete winding vectors for Gaussian scalar returns -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
noncomputable section
open PrescribedTimes EmptyVisitFlux EmptyVisitFlux.PairClocks SharpOccupation Real MeasureTheory Finset Filter Set
open Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
open scoped Classical Matrix.Norms.L2Operator

/-- On each physical coupling box, a finite set of marked centres decodes all compatible winding vectors. -/
theorem shell_catalogue (n B T : ℕ) (keep : (PrefixIndex n→ℝ) → ℝ → Prop) :
    let p := Fintype.card (PrefixIndex n)
    let U := 1024*(p+1)*(T+1)
    let V := 1024*(p+1)*(B+1)
    ∃ F : Finset (Bits (n+2)→ℤ), F.card ≤ 2^(n+2)*(T*V+1)*(2*B*U+1)^p ∧
      (∀ q∈F, ∃ y s a, keep y s ∧ let E := (prefixGenerator n y).2.isHermitian.eigenvalues
        q=fun j => ⌊s*(E a-E j)+1/2⌋) ∧
      ∀ u : PathShell n, (∀ i, |u i| ≤ (B:ℝ)) → ∀ t : ℝ, t/(2*π)∈Icc (0:ℝ) T →
        (∀ (y : PrefixIndex n→ℝ) (s : ℝ), 0 ≤ s → s ≤ t/(2*π) → t/(2*π)-s ≤ (1:ℝ)/V → (∀ i, |u (pathCoeffEquiv n i)-y i| ≤ (1:ℝ)/U) → keep y s) →
        let H : selfAdjoint (SharpOccupation.Register (n+2)) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
        let E := H.2.isHermitian.eigenvalues
        t∈SharpOccupation.visitSet H 0 (1/10) → ∀ a, ∃ q∈F, ∀ j,
          |t/(2*π)*(E a-E j)-q j| ≤ physicalArc (1/10) := by
  intro p U V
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
  obtain ⟨F,hcard,hkeep,hcode⟩ := winding_catalogue g B T keep hb hg
  refine ⟨F,?_,hkeep,?_⟩
  · have hd : Fintype.card (Bits (n+2))=2^(n+2) := by
      change Fintype.card (Fin (n+2) → Bool)=_
      rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    rw [←hd]
    exact hcard
  · intro u hu t ht hgood H energy hfit a
    let x := fun i => u (pathCoeffEquiv n i)
    have hH : prefixGenerator n x=H := Subtype.ext (numberedGenerator_shell u)
    have hE (j) : E x j=energy j := by dsimp only [E]; rw [hH]
    have hε : (0:ℝ)<1/10 := by norm_num
    have hs : (1/10:ℝ)<sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    obtain ⟨hr,htol⟩ := physicalArc_spec hε hs
    have hlarge : (1/10:ℝ)<zeroGateArcTolerance (1/8) :=
      (by norm_num : (1/10:ℝ)<3*(1/8)).trans_le (three_mul_le_arcTolerance (by norm_num) (by norm_num))
    have hsmall : physicalArc (1/10)<1/8 := (strictMonoOn_zeroGateArcTolerance.lt_iff_lt
      ⟨hr.1.le,hr.2.le⟩ (by norm_num)).mp (by rw [htol]; exact hlarge)
    let w (j) := -energy j/(2*π)
    have hphase := (physical_visit H hε hs t).mpr hfit
    choose m hm using fun j => integer_beats_of_fit w t hr.1.le hphase j a
    have hq (j) : |t/(2*π)*(energy a-energy j)-(m j:ℝ)| ≤ physicalArc (1/10) := by
      have id : t/(2*π)*(energy a-energy j)=t*(w j-w a) := by dsimp only [w]; ring
      rw [id]; exact hm j
    exact ⟨m,hcode x (fun i => hu _) _ ht hgood a m (fun j => by simpa only [g,hE] using (hq j).trans hsmall.le),hq⟩

/-- A deterministic packet, chosen before drawing the infinite chain, contains the full
winding vector at every scalar fit before the horizon and hence at each such original return.
Its exponent counts the Gaussian coefficients and one time coordinate. -/
theorem gaussian_winding_catalogues :
    ∃ F : (n T : ℕ) → Finset (Bits (n+2)→ℤ),
      (∀ n T, let p := Fintype.card (PrefixIndex n)
        (F n T).card ≤ 2^(n+2)*(T*(1024*(p+1)*(n+2+1))+1)*(2*(n+2)*(1024*(p+1)*(T+1))+1)^p) ∧
      ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
        let u := pathPauliDisorderShell ω n
        let H : selfAdjoint (SharpOccupation.Register (n+2)) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
        let E := H.2.isHermitian.eigenvalues
        ∀ T : ℕ, ∀ t : ℝ, t/(2*π)∈Icc (0:ℝ) T → t∈SharpOccupation.visitSet H 0 (1/10) →
          ∀ a, ∃ q∈F n T, ∀ j, |t/(2*π)*(E a-E j)-q j| ≤ physicalArc (1/10) := by
  choose F hF _ hfit using fun n T => shell_catalogue n (n+2) T (fun _ _ => True)
  refine ⟨F,hF,?_⟩
  obtain ⟨_,B,_,hB,hmass⟩ := gaussian_path_eventual_coefficient_mass
  obtain ⟨m,hm⟩ := exists_nat_gt B
  filter_upwards [hmass] with ω hω
  filter_upwards [hω,eventually_ge_atTop m] with n hn hmn
  intro u H E T t ht hh
  apply hfit n T u _ t ht (fun _ _ _ _ _ _ => trivial) hh
  intro l
  have hBN : B ≤ (n+2:ℕ) := hm.le.trans (by exact_mod_cast (by omega : m ≤ n+2))
  have hupper := mul_le_mul_of_nonneg_right hBN (Nat.cast_nonneg (n+2))
  have hnorm : ‖u‖ ≤ (n+2:ℕ) := by nlinarith only [hn.2,hupper,norm_nonneg u,Nat.cast_nonneg (α:=ℝ) (n+2)]
  exact (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u l : |u l| ≤ ‖u‖).trans hnorm

#print axioms gaussian_winding_catalogues
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
