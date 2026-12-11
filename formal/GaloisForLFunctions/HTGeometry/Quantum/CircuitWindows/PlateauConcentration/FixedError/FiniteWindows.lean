import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.FixedError.WindowPasting
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ExactSynthesis.DimensionBounds.MaximumWindows

/-! # Finite-record doubly exponential windows relative to the orbit maximum -/

open Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError
open SharpOccupation
open private shifted_record from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.FixedError.WindowPasting
noncomputable section

private theorem shifted_failure (A : Set ℝ) (hA : MeasurableSet A) (a T z : ℝ) :
    volume.real (Icc a (a+T) \ (fun t : ℝ => t+z) ⁻¹' A) =
      volume.real (Icc (a+z) (a+z+T) \ A) := by
  convert shifted_record Aᶜ hA.compl a T z using 1 <;> congr 1 <;> ext t <;>
    simp only [Set.mem_sdiff,mem_preimage,mem_compl_iff,mem_inter_iff,and_comm]

/-- A finite-record failure estimate for a whole window extends to n
contiguous copies, with n times the original failure allowance. -/
theorem finite_window_pasting (Q : ℝ→Prop) (E : Set ℝ) (hE : MeasurableSet E)
    (R p G : ℝ) (hfail : ∀ a T : ℝ, 0≤T →
      volume.real (Icc a (a+T) \ E) ≤ p*(T+G))
    (hQ : ∀ z∈E, ∀ h : ℝ, |h|≤R → Q (z+h)) (n : ℕ) (hn : 1≤n) :
    ∃ F : Set ℝ, MeasurableSet F ∧
      (∀ a T : ℝ, 0≤T → volume.real (Icc a (a+T) \ F) ≤ (n:ℝ)*p*(T+G)) ∧
      ∀ z∈F, ∀ h : ℝ, |h|≤(n:ℝ)*R → Q (z+h) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨E,hE,by simpa only [Nat.cast_one,one_mul] using hfail,
      by simpa only [Nat.cast_one,one_mul] using hQ⟩
  | succ n _ ih =>
    obtain ⟨F,hF,hFbad,hFgood⟩ := ih
    let A := (fun t : ℝ => t+ -R) ⁻¹' F
    let B := (fun t : ℝ => t+(n:ℝ)*R) ⁻¹' E
    refine ⟨A∩B,(hF.preimage (measurable_id.add_const (-R))).inter
      (hE.preimage (measurable_id.add_const ((n:ℝ)*R))),?_,?_⟩
    · intro a T hT
      let I := Icc a (a+T)
      have he : I \ (A∩B) = (I \ A) ∪ (I \ B) := by
        ext t
        simp only [Set.mem_sdiff,mem_inter_iff,mem_union]
        tauto
      have ha : volume.real (I \ A) ≤ (n:ℝ)*p*(T+G) :=
        (shifted_failure F hF a T (-R)).le.trans (hFbad _ T hT)
      have hb : volume.real (I \ B) ≤ p*(T+G) :=
        (shifted_failure E hE a T ((n:ℝ)*R)).le.trans (hfail _ T hT)
      change volume.real (I \ (A∩B)) ≤ _
      rw [he]
      apply (measureReal_union_le ..).trans ((add_le_add ha hb).trans_eq ?_)
      push_cast
      ring
    · intro z hz h hh
      rw [Nat.cast_succ,add_mul,one_mul] at hh
      obtain ⟨hlo,hhi⟩ := abs_le.mp hh
      by_cases hs : h≤(n:ℝ)*R-R
      · have h' := hFgood (z+ -R) hz.1 (h+R)
          (abs_le.mpr ⟨by linarith only [hlo],by linarith only [hs]⟩)
        simpa only [show z+ -R+(h+R)=z+h by ring] using h'
      · have h' := hQ (z+(n:ℝ)*R) hz.2 (h-(n:ℝ)*R)
          (abs_le.mpr ⟨by linarith only [lt_of_not_ge hs],by linarith only [hhi]⟩)
        simpa only [show z+(n:ℝ)*R+(h-(n:ℝ)*R)=z+h by ring] using h'

/-- On every finite observation record the actual square-root maximum
threshold persists for doubly exponential intervals, with a failure charge
exponentially small in the Hilbert dimension. -/
theorem gaussian_square_root_maximum_long_windows :
    ∃ c : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let D : ℕ := 2^K
      let R : ℝ := (2:ℝ)^(D/8)*((D:ℝ)/2^(14*K.sqrt))
      let G : ℝ := (2:ℝ)^(D^c)
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      ∃ m > nearHilbertContinuousCircuitBudget K, m ≤ 35*D^2 ∧
        IsRecurrentOrbitCircuitMaximumAt H (1/10) m ∧ ∃ F : Set ℝ, MeasurableSet F ∧
          (∀ a T : ℝ, 0 ≤ T → volume.real (Icc a (a+T) \ F) ≤ (1/2:ℝ)^(D/8)*(T+G)) ∧
          ∀ z∈F, ∀ h : ℝ, |h| ≤ R → ∀ s : ℕ,
            HasProjectiveCircuitApproximation K (1/10) s (unitaryEvolution H.val (z+h)) →
              m < 35*(14*(K+1)*s)^2 := by
  obtain ⟨c,hw⟩ := DiagonalSynthesis.MultiplexedPhases.gaussian_maximum_windows
  refine ⟨c,?_⟩
  filter_upwards [hw] with ω hw
  filter_upwards [hw] with k hk
  intro K D R G H
  obtain ⟨m,hP,hm,hmax,E,hE,hfail,hQ⟩ := hk
  let q := D/8
  let Q := fun t : ℝ => ∀ s : ℕ, HasProjectiveCircuitApproximation K (1/10) s (unitaryEvolution H.val t) →
    m<35*(14*(K+1)*s)^2
  have h8 : 8*q=D := by
    have he : D=2^k*8 := by dsimp only [D,K]; rw [pow_add]; norm_num
    dsimp only [q]
    rw [he,Nat.mul_div_cancel _ (by decide : 0<8),Nat.mul_comm]
  have hn : 1≤(2:ℕ)^q := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  obtain ⟨F,hF,hFbad,hFgood⟩ := finite_window_pasting Q E hE _ _ _ hfail hQ (2^q) hn
  refine ⟨m,hP,hm,hmax,F,hF,?_,?_⟩
  · intro a T hT
    apply (hFbad a T hT).trans
    apply mul_le_mul_of_nonneg_right _ (add_nonneg hT (show 0≤G by dsimp only [G]; positivity))
    push_cast
    change (2:ℝ)^q*(4/5:ℝ)^D ≤ (1/2:ℝ)^q
    rw [show (2:ℝ)^q*(4/5:ℝ)^D = (2*(4/5:ℝ)^8)^q by rw [mul_pow,←pow_mul,h8]]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) q
  · intro z hz h hh
    apply hFgood z hz h
    simpa only [R,q,D,K,Nat.cast_pow,Nat.cast_ofNat] using hh

#print axioms gaussian_square_root_maximum_long_windows
end
end GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError
