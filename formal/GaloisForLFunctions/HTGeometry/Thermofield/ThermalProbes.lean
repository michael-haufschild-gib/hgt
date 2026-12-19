import GaloisForLFunctions.HTGeometry.Thermofield.CollectiveSpectra
import GaloisForLFunctions.HTGeometry.Quantum.RecoveringAStateUpToItsChargeReference

/-!
# State recovery by Hermitian limits of thermal measurements

Consider the original operator and its finite Gibbs mirror in a common
basis. A Hermitian matrix can occur on the direct side of a convergent
pair precisely when it preserves the energy sectors. It can then be held
fixed at every temperature.

Test one state on many copies against all these limiting observables.
Using total energy on the copies recovers the state up to a single phase
rotation by energy, at the finite copy threshold for charge observations.
-/

open scoped Matrix ComplexConjugate ComplexOrder
namespace GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit
open Quantum Quantum.TensorObservation
open CollectiveDiophantineGeometry.Simplex
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The direct limit of a common family need only be Hermitian in the limit. -/
def Probe (e : ι → ℕ) (X : Matrix ι ι ℂ) : Prop :=
  X.IsHermitian ∧ ∃ A P, HasLimit (fun _ : Unit => e) A P ∧ P none = X

omit [Fintype ι] [Nonempty ι] in
private theorem one (e : ι → ℕ) :
    Presents (fun _ : Unit => e) (fun i j => e i - e j) := by
  intro i j
  dsimp only
  refine ⟨fun _ => by omega,?_⟩
  by_cases h : e i ≤ e j
  · exact Or.inl (by omega)
  · exact Or.inr ⟨(),by omega⟩

/-- Direct Hermitian limits are precisely the observables preserving the
energy decomposition. No growth or regularity condition on the path is needed
beyond simultaneous convergence. -/
theorem probe_iff (e : ι → ℕ) (X : Matrix ι ι ℂ) :
    Probe e X ↔ X.IsHermitian ∧ ∀ i j, e i ≠ e j → X i j = 0 := by
  constructor
  · rintro ⟨hx,A,P,hp,rfl⟩
    have h := ((one e).compatible_iff P).mpr ⟨A,hp⟩
    have hi (i j : ι) (he : e j < e i) : P none i j = 0 :=
      h.1 none i j (by simp only [weight];omega)
    refine ⟨hx,fun i j he => ?_⟩
    rcases lt_or_gt_of_ne he with hlt | hgt
    · rw [← hx.apply,hi j i hlt,star_zero]
    · exact hi i j hgt
  · rintro ⟨hx,he⟩
    have hf : ∃ A, HasLimit (fun _ : Unit => e) A (fun _ => X) := by
      apply ((one e).compatible_iff _).mp
      refine ⟨fun q i j hw => he i j (fun hij => hw ?_),fun _ _ _ _ _ _ => rfl⟩
      cases q <;> simp [weight,hij]
    exact ⟨hx,hf.choose,_,hf.choose_spec,rfl⟩

theorem probe_constant (e : ι → ℕ) (X : Matrix ι ι ℂ) (hx : Probe e X)
    {t : ℝ} (ht : 0 < t) : channel (fun _ : Unit => e) t X = fun _ => X := by
  funext q
  cases q with
  | none => rfl
  | some a =>
    apply Matrix.ext
    intro i j
    rw [channel_some ht]
    by_cases h : e i = e j
    · rw [h,div_self (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne')),one_mul]
    · rw [((probe_iff e X).mp hx).2 i j h,mul_zero]

variable [DecidableEq ι]

omit [Nonempty ι] in
private theorem pinch_hermitian (e : ι → ℕ) {A : Matrix ι ι ℂ} (ha : A.IsHermitian) :
    (chargePinch e A).IsHermitian := by
  apply Matrix.ext
  intro i j
  rw [Matrix.conjTranspose_apply,chargePinch_apply,chargePinch_apply]
  by_cases h : e i = e j
  · rw [if_pos h.symm,if_pos h,ha.apply]
  · rw [if_neg (Ne.symm h),if_neg h,star_zero]

/-- Equality as measured by all thermally attainable Hermitian observables
is equality of the corresponding block-diagonal parts. -/
theorem probe_pairing (e : ι → ℕ) {A B : Matrix ι ι ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (∀ X, Probe e X → (X * A).trace = (X * B).trace) ↔ chargePinch e A = chargePinch e B := by
  have eq (X Y : Matrix ι ι ℂ) (he : Probe e X) :
      (X * chargePinch e Y).trace = (X * Y).trace := by
    rw [← trace_chargePinch_mul, (chargePinch_eq_self_iff e X).mpr ((probe_iff e X).mp he).2]
  constructor
  · intro h
    let D := chargePinch e A - chargePinch e B
    have hd : Probe e D := by
      apply (probe_iff e D).mpr
      refine ⟨(pinch_hermitian e ha).sub (pinch_hermitian e hb),fun i j hij => ?_⟩
      simp only [D,Matrix.sub_apply,chargePinch_apply,if_neg hij,sub_zero]
    apply sub_eq_zero.mp
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    change (Dᴴ * D).trace = 0
    rw [hd.1.eq,show D * D = D * chargePinch e A - D * chargePinch e B from mul_sub _ _ _,
      Matrix.trace_sub,eq D A hd,eq D B hd,h D hd,sub_self]
  · intro h X hx
    rw [← eq X A hx,← eq X B hx,h]

/-- Entrywise tensor power in a common basis. -/
def repeated (A : Matrix ι ι ℂ) (n : ℕ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  fun u v => ∏ j, A (u j) (v j)

omit [Nonempty ι] [DecidableEq ι] [Fintype ι] in
theorem repeated_hermitian {A : Matrix ι ι ℂ} (ha : A.IsHermitian) (n : ℕ) :
    (repeated A n).IsHermitian := by
  apply Matrix.ext
  intro u v
  rw [Matrix.conjTranspose_apply]
  simp only [repeated,star_prod,ha.apply]

/-- The same microscopic energy is used across all copies. -/
def totalEnergy (e : ι → ℕ) (n : ℕ) : (Fin n → ι) → ℕ :=
  together (fun _ : Unit => e) n ()

def charge (e : ι → ℕ) (i : ι) : ℤ := e i

omit [Nonempty ι] in
theorem block_observation (e : ι → ℕ) (A : Matrix ι ι ℂ) (n : ℕ) :
    chargePinch (totalEnergy e n) (repeated A n) = observe (charge e) A n := by
  apply Matrix.ext
  intro u v
  rw [chargePinch_apply,observe_entry]
  simp only [displacement,charge,Finset.sum_sub_distrib,sub_eq_zero,totalEnergy,
    together,repeated,← Nat.cast_sum,Int.ofNat_inj]

/-- Equality on the limiting thermal observables is equivalent to equality
of one tensor measurement at a shared charge reference. -/
theorem thermal_observation (e : ι → ℕ) {A B : Matrix ι ι ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (n : ℕ) :
    (∀ X, Probe (totalEnergy e n) X →
      (X * repeated A n).trace = (X * repeated B n).trace) ↔
      observe (charge e) A n = observe (charge e) B n := by
  rw [probe_pairing _ (repeated_hermitian ha n) (repeated_hermitian hb n),
    block_observation,block_observation]

/-- A finite number of copies, with only thermally admissible observables,
recovers each trace-one Hermitian input up to one energy rotation. -/
theorem thermal_fibre (e : ι → ℕ) {A B : Matrix ι ι ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (htA : A.trace = 1) (htB : B.trace = 1)
    (Q : ℕ) (hQ : ∀ a : Edge A,
      (edgeGap (charge e) a / content (edgeGap (charge e) (A:=A))).natAbs ≤ Q) :
    let N := max 2 (2*Q-1)
    (∀ X, Probe (totalEnergy e N) X →
      (X * repeated A N).trace = (X * repeated B N).trace) ↔
      ∃ t : Circle, B = twist (charge e) t A := by
  intro N
  exact (thermal_observation e ha hb N).trans
    (single_state_fiber (charge e) ha hb htA htB Q hQ)

end
end GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit
