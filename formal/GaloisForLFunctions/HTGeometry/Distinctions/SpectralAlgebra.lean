import GaloisForLFunctions.HTGeometry.Distinctions.ModeCoordinates

/-!
# All anonymous operators and their frequencies

The support filtration becomes polynomial interpolation in
the distinct frequencies. At each state every projection
has the same diagonal entry, its relative multiplicity.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Motion

open Finset
open scoped Matrix

variable {X : Type*} [Fintype X] [DecidableEq X] {k i j : ℕ}

variable {M : Kernel X k}

theorem step_energy (m : 2*k ≤ Fintype.card X) (l : i ≤ k) :
    step X k ℂ * modes X k i =
      ((valency (Fintype.card X) k : ℂ) - energy X i) • modes X k i := by
  have e : step X k ℂ = (valency (Fintype.card X) k : ℂ) • (1 : Kernel X k) - lap X k := by
    rw [lap,sub_sub_cancel]
  rw [e,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,modes_left m l,sub_smul]

theorem power_energy (m : 2*k ≤ Fintype.card X) (l : i ≤ k) (d : ℕ) :
    step X k ℂ ^ d * modes X k i =
      ((valency (Fintype.card X) k : ℂ) - energy X i) ^ d • modes X k i := by
  induction d with
  | zero => rw [pow_zero,pow_zero,Matrix.one_mul,one_smul]
  | succ d ih =>
    rw [pow_succ,Matrix.mul_assoc,step_energy m l,Matrix.mul_smul,ih,smul_smul,pow_succ']

def evaluate (a : ℕ → ℂ) (r : ℕ) (z : ℂ) := ∑ d ∈ range r, a d * z ^ d

theorem interpolation (m : 2*k ≤ Fintype.card X) (a : ℕ → ℂ) (r : ℕ) :
    series X k a r = mix X k
      (fun i => evaluate a r ((valency (Fintype.card X) k : ℂ) - energy X i)) := by
  apply by_modes
  intro i l
  rw [series,Matrix.sum_mul]
  apply Matrix.ext
  intro s t
  simp only [Matrix.sum_apply,Matrix.smul_mul,power_energy m l,smul_smul,
    Matrix.smul_apply,smul_eq_mul,evaluate,sum_mul]

theorem spectral_iff (m : 2*k ≤ Fintype.card X) :
    Invariant M ↔ ∃ a, M = mix X k a := by
  constructor
  · intro h
    obtain ⟨a,rfl⟩ := full_algebra.mp h
    exact ⟨_,interpolation m a _⟩
  rintro ⟨a,rfl⟩
  exact invariant_mix

theorem radial_trace (h : Radial M) (s : State X k) :
    M.trace = ((Fintype.card X).choose k : ℂ) * M s s := by
  have g (t : State X k) : M t t = M s s :=
    h (((gap_zero _ _).mpr rfl).trans ((gap_zero _ _).mpr rfl).symm)
  change ∑ t, M t t = _
  simp only [g,sum_const,card_univ,states,nsmul_eq_mul]

theorem diagonal (m : 2*k ≤ Fintype.card X) (l : i ≤ k) (s : State X k) :
    modes X k i s s = (multiplicity (Fintype.card X) i : ℂ) /
      ((Fintype.card X).choose k : ℂ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))),
    mul_comm,← radial_trace (invariant_iff.mp (invariant_modes X k i)),modes_trace m l]

theorem diag_ne (m : 2*k ≤ Fintype.card X) (l : i ≤ k) (s : State X k) :
    modes X k i s s ≠ 0 := by
  rw [diagonal m l]
  exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (mult_pos (by omega))))
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega))))

theorem no_hidden_mode (m : 2*k ≤ Fintype.card X) {z : ℂ}
    {v : State X k → ℂ} (n : v ≠ 0) (e : lap X k *ᵥ v = z • v) :
    ∃ i ≤ k, energy X i = z := by
  by_contra h
  have zero (i : ℕ) (l : i ≤ k) : modes X k i *ᵥ v = 0 := by
    have a := congrArg (fun w => modes X k i *ᵥ w) e
    rw [Matrix.mulVec_mulVec,modes_right m l,Matrix.smul_mulVec,Matrix.mulVec_smul] at a
    funext s
    apply by_contra
    intro u
    have b := congrFun a s
    exact h ⟨i,l,mul_right_cancel₀ (show (modes X k i *ᵥ v) s ≠ 0 from u) b⟩
  apply n
  calc
    _ = (∑ i ∈ range (k+1), modes X k i) *ᵥ v := by rw [resolution,Matrix.one_mulVec]
    _ = 0 := by
      rw [Matrix.sum_mulVec]
      exact sum_eq_zero fun i l => zero _ (Nat.le_of_lt_succ (mem_range.mp l))

theorem eigenvalues (m : 2*k ≤ Fintype.card X) (z : ℂ) :
    (∃ v : State X k → ℂ, v ≠ 0 ∧ lap X k *ᵥ v = z • v) ↔ ∃ i ≤ k, energy X i = z := by
  refine ⟨fun ⟨_,n,h⟩ => no_hidden_mode m n h,?_⟩
  rintro ⟨i,l,rfl⟩
  have a : ∃ v, modes X k i *ᵥ v ≠ 0 := by
    by_contra g
    apply modes_ne m l
    apply Matrix.mulVec_injective
    funext v
    rw [Matrix.zero_mulVec]
    exact by_contra fun w => g ⟨v,w⟩
  obtain ⟨v,n⟩ := a
  exact ⟨_,n,by rw [Matrix.mulVec_mulVec,modes_left m l,Matrix.smul_mulVec]⟩

#print axioms interpolation
#print axioms spectral_iff
#print axioms diagonal
#print axioms diag_ne
#print axioms no_hidden_mode
#print axioms eigenvalues

end Motion

end GaloisForLFunctions.HTGeometry.Distinctions
