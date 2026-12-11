import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.PhysicalMinors.Charges
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.WalshCharge
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.MovingParameters

/-! # Polynomial-height global tests for affine forms in physical gap ratios -/

open Finset
namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.PhysicalMinors
open SpectralJets.OrderedCrossings
noncomputable section

def ratioForm {I : Type*} {j : ℕ} (E : I→ℝ) (a b : I) (f g : Fin j→I) (z : ℤ) (w : Fin j→ℤ) :=
  (z:ℝ)+∑ i,(w i:ℝ)*((E (f i)-E (g i))/(E a-E b))

private theorem clear_denominator {I : Type*} [Fintype I] [DecidableEq I] {j : ℕ}
    (E : I→ℝ) {a b : I} (hab : E a≠E b) (f g : Fin j→I) (z : ℤ) (w : Fin j→ℤ) :
    ratioForm E a b f g z w*(E a-E b)=∑ i,(charge a b f g z w i:ℝ)*E i := by
  rw [ratioForm,add_mul,sum_mul,charge_reading]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mul_assoc,div_mul_cancel₀ _ (sub_ne_zero.mpr hab)]

/-- The ordered energies of one simple spectrum in the half-unit box
detect the relation with a margin depending only on the dimension. -/
theorem ratio_witness (n : ℕ) {j : ℕ} {a b : Fin (2^(n+2))} (hab : a≠b)
    (f g : Fin j→Fin (2^(n+2))) (z : ℤ) (w : Fin j→ℤ) (hc : charge a b f g z w≠0) :
    ∃ u : PathShell n, let E := orderedLevels u
      (∀ l, |u l|≤1/2) ∧ StrictMono E ∧ 1/(2*(2:ℝ)^(n+2))≤|ratioForm E a b f g z w| := by
  let D := (2:ℝ)^(n+2)
  have hD : 0<D := by dsimp only [D]; positivity
  obtain ⟨v,hbox,hu,hg⟩ := integer_charge_witness n _ hc (charge_balanced ..) 0
  let E := orderedLevels v
  have hlt : StrictMono E := fun i j hij => by have := (hg i j hij).1; linarith only [this]
  have hden : |E a-E b|≤D := by
    rcases lt_or_gt_of_ne hab with h|h
    · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr (hlt h))]
      exact (hg _ _ h).2.le
    · rw [abs_of_pos (sub_pos.mpr (hlt h))]
      exact (hg _ _ h).2.le
  rw [sub_zero] at hu
  have hm := congrArg abs (clear_denominator E (hlt.injective.ne hab) f g z w)
  rw [abs_mul] at hm
  have hhalf := hu.trans (hm.symm.le.trans (mul_le_mul_of_nonneg_left hden (abs_nonneg _)))
  let u : PathShell n := WithLp.toLp 2 fun l => (1/D)*v l
  have hs := one_div_pos.mpr hD
  have he (i) : orderedLevels u i=(1/D)*E i := congrFun (ordered_scale v hs) i
  refine ⟨u,?_,?_,?_⟩
  · intro l
    change |(1/D)*v l|≤1/2
    rw [abs_mul,abs_of_pos hs]
    calc _ ≤ (1/D)*(D/2) := mul_le_mul_of_nonneg_left (hbox l) hs.le
         _ = _ := by field_simp
  · intro i k hik
    rw [he,he]
    exact mul_lt_mul_of_pos_left (hlt hik) hs
  · have hr : ratioForm (orderedLevels u) a b f g z w=ratioForm E a b f g z w := by
      unfold ratioForm
      simp_rw [he,←mul_sub,mul_div_mul_left _ _ hs.ne']
    rw [hr]
    apply (div_le_iff₀ (by positivity)).mpr
    change 1≤|ratioForm E a b f g z w| * (2*D)
    linarith only [hhalf]

theorem simple_seed (n : ℕ) {a b : Fin (2^(n+2))} (hab : a≠b) :
    ∃ u : PathShell n, (∀ l, |u l|≤1/2) ∧ StrictMono (orderedLevels u) := by
  let f (_ : Fin 0) := a
  let w (_ : Fin 0) : ℤ := 0
  have hh : charge a b f f 1 w≠0 := by
    intro hz
    have h := charge_reading a b f f 1 w (fun i => if i=a then 1 else 0)
    simp [hz,hab.symm] at h
  obtain ⟨u,hu,hmono,_⟩ := ratio_witness n hab f f 1 w hh
  exact ⟨u,hu,hmono⟩

#print axioms ratio_witness
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.PhysicalMinors
