import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Snapshots
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling.Minimax

/-!
# Quantitative recovery and a sharp precision obstruction

On a short time band, a clipped inverse-cosine statistic estimates any
squared interaction directly from noisy pair probabilities. Its radius
depends on the number of active sites and never on the other interaction
coefficients separately. A two-level example exhibits the exact minimax
cost against a flat spectrum, even allowing all preparations.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset Sampling Real

variable {V : Type*} [Fintype V] [DecidableEq V] {t ε r : ℝ}
  {s : Finset V} {E : Finset V → ℝ} {p : Finset V → Finset V → ℝ}

/-- Absolute joint interaction, expressed as a squared phase. -/
def strength (E : Finset V → ℝ) (t : ℝ) (s : Finset V) :=
  (t * finiteTorusCharacterDetuning (contrast s) E) ^ 2

theorem strength_formula (K : Finset (Finset V)) (c : Finset V → ℝ) (t : ℝ) (s : Finset V) :
    strength (energy K c) t s = if s ∈ K then (t * c s) ^ 2 else 0 := by
  rw [strength,contrast_detuning]
  split
  · rw [mul_pow,mul_pow,← pow_mul,mul_comm s.card 2,pow_mul]
    simp [mul_pow]
  simp

theorem contrast_size (s : Finset V) : size (contrast s) = (2 : ℝ) ^ s.card := by
  rw [size_eq,contrast_variation,Nat.cast_pow,Nat.cast_ofNat]

/-- Error from one measured table. Only pairs inside the chosen subcube
are used by this contrast. -/
theorem interaction_error (hs : s.Nonempty)
    (band : ∀ x y, x ⊆ s → y ⊆ s → |t * (E x - E y)| ≤ π / 2)
    (err : ∀ x y, x ⊆ s → y ⊆ s → |p x y - snapshot (pair x y) E t| ≤ ε) :
    |estimate (contrast s) p - strength E t s| ≤
      π ^ 2 * ((2 : ℝ) ^ s.card) ^ 2 * ε / 2 := by
  have active (x : Finset V) (h : contrast s x ≠ 0) : x ⊆ s :=
    by_contra fun n => h (if_neg n)
  have h := estimate_error (z := contrast s) (E := E) (t := t) (ε := ε)
    (contrast_balanced hs) p
    (fun i j a b => band i j (active i a) (active j b))
    (fun i j a b => by rw [← pair_snapshot]; exact err i j (active i a) (active j b))
  rw [radius,contrast_size] at h
  exact h

/-- Noisy recognition of arbitrary interaction families. The margin
is needed only on forbidden terms, with no genericity assumption. -/
theorem robust_membership {K : Finset (Finset V)} (hK : ∅ ∈ K)
    (band : ∀ x y, |t * (E x - E y)| ≤ π / 2)
    (err : ∀ x y, |p x y - snapshot (pair x y) E t| ≤ ε)
    (margin : ∀ s ∉ K, finiteTorusCharacterDetuning (contrast s) E ≠ 0 →
      π ^ 2 * ((2 : ℝ) ^ s.card) ^ 2 * ε < strength E t s) :
    Fits K E ↔ ∀ s ∉ K,
      estimate (contrast s) p ≤ π ^ 2 * ((2 : ℝ) ^ s.card) ^ 2 * ε / 2 := by
  rw [fits_iff]
  refine forall_congr' fun s => forall_congr' fun n => ?_
  have hs : s.Nonempty := nonempty_iff_ne_empty.mpr (fun e => n (e.symm ▸ hK))
  have e := interaction_error hs (fun x y _ _ => band x y) (fun x y _ _ => err x y)
  obtain ⟨a,b⟩ := abs_sub_le_iff.mp e
  constructor
  · intro d
    simpa [strength,d] using a
  intro test
  by_contra u
  linarith only [test,b,margin s n u]

omit [DecidableEq V] in
private theorem short_time (E : Finset V → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ i j, |t * (E i - E j)| ≤ π / 2 := by
  let gap := fun x : Finset V × Finset V => |E x.1 - E x.2|
  obtain ⟨v,_,m⟩ := exists_max_image univ gap univ_nonempty
  have pos : 0 < gap v + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  let t := (π / 2) / (gap v + 1)
  have ht : 0 < t := div_pos (by positivity) pos
  refine ⟨t,ht,fun i j => ?_⟩
  rw [abs_mul,abs_of_pos ht]
  have l : |E i - E j| ≤ gap v := m (i,j) (mem_univ _)
  exact (mul_le_mul_of_nonneg_left (l.trans (le_add_of_nonneg_right zero_le_one)) ht.le).trans_eq
    (div_mul_cancel₀ _ pos.ne')

private theorem positive_tolerance (E : Finset V → ℝ) (ht : 0 < t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s, finiteTorusCharacterDetuning (contrast s) E ≠ 0 →
      π ^ 2 * ((2 : ℝ) ^ s.card) ^ 2 * ε < strength E t s := by
  let C := fun s : Finset V => π ^ 2 * ((2 : ℝ) ^ s.card) ^ 2
  have cp (s : Finset V) : 0 < C s := by unfold C; positivity
  let q := fun s => if finiteTorusCharacterDetuning (contrast s) E = 0 then 1
    else strength E t s / C s
  have qp (s : Finset V) : 0 < q s := by
    unfold q
    split
    · exact zero_lt_one
    next n => exact div_pos (sq_pos_of_ne_zero (mul_ne_zero ht.ne' n)) (cp s)
  obtain ⟨v,_,m⟩ := exists_min_image univ q univ_nonempty
  refine ⟨q v / 2,by have := qp v; positivity,fun s n => ?_⟩
  have b : q v / 2 < q s := (show q v / 2 < q v by linarith only [qp v]).trans_le
    (m s (mem_univ _))
  unfold q at b
  rw [if_neg n,lt_div_iff₀ (cp s),mul_comm] at b
  exact b

/-- Every table admits a positive sampling time and a strictly positive
error tolerance working simultaneously for all interaction families.
The two calibration values can depend on the table. -/
theorem calibrated (E : Finset V → ℝ) :
    ∃ t ε : ℝ, 0 < t ∧ 0 < ε ∧
      (∀ s : Finset V, s.Nonempty →
        estimate (contrast s) (fun x y => snapshot (pair x y) E t) = strength E t s) ∧
      ∀ p : Finset V → Finset V → ℝ,
        (∀ x y, |p x y - snapshot (pair x y) E t| ≤ ε) →
        ∀ K : Finset (Finset V), ∅ ∈ K → (Fits K E ↔ ∀ s ∉ K,
          estimate (contrast s) p ≤ π ^ 2 * ((2 : ℝ) ^ s.card) ^ 2 * ε / 2) := by
  obtain ⟨t,ht,band⟩ := short_time E
  obtain ⟨ε,hε,margin⟩ := positive_tolerance E ht
  refine ⟨t,ε,ht,hε,?_,fun p e _ hK => robust_membership hK band e (fun s _ => margin s)⟩
  intro s a
  simp only [pair_snapshot]
  exact exact_estimate (contrast_balanced a) (fun i j _ _ => band i j)

/-- Exact minimax against a constant spectrum. In the no-wrap band,
a d-site interaction of magnitude at least 2^d r forces some prepared
pair to lose at least sin²(tr). A single table attains this lower
bound against all normalized populations, including non-pair states. -/
theorem interaction_minimax (hs : s.Nonempty) (a : 0 ≤ r) (b : |t| * r ≤ π / 2) :
    (∀ E : Finset V → ℝ, (∀ i j, |t * (E i - E j)| ≤ π) →
      (2 : ℝ) ^ s.card * r ≤ |finiteTorusCharacterDetuning (contrast s) E| →
      ∃ i j, sin (t * r) ^ 2 ≤ 1 - snapshot (pair i j) E t) ∧
    (∃ E : Finset V → ℝ, (∀ i j, |t * (E i - E j)| ≤ π) ∧
      finiteTorusCharacterDetuning (contrast s) E = (2 : ℝ) ^ s.card * r ∧
      ∀ w : Finset V → ℝ, Probability w → 1 - snapshot w E t ≤ sin (t * r) ^ 2) := by
  have nz : 0 < size (contrast s) := by rw [contrast_size]; positivity
  have h := minimax (z := contrast s) (contrast_balanced hs) nz a b
  rw [contrast_size] at h
  simp only [snapshot_eq]
  exact h

/-- The same extremal table works over the entire bounded interval.
This obstructs uniform discrimination by any normalized populations. -/
theorem hidden_interaction (s : Finset V) (a : 0 ≤ r) {T : ℝ} (b : T * r ≤ π / 2) :
    ∃ E : Finset V → ℝ,
      finiteTorusCharacterDetuning (contrast s) E = (2 : ℝ) ^ s.card * r ∧
      ∀ w : Finset V → ℝ, Probability w → ∀ t, |t| ≤ T →
        |snapshot w E t - snapshot w (fun _ => 0) t| ≤ (T * r) ^ 2 := by
  refine ⟨bipolar (contrast s) r,?_,fun w hw t d => ?_⟩
  · rw [finiteTorusCharacterDetuning,bipolar_sum,contrast_size]
  rw [snapshot_eq,snapshot_eq,flat_survival hw,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (survival_le_one hw _ _))]
  have q := mul_le_mul_of_nonneg_right d a
  refine (loss_upper hw a (q.trans b) (bipolar_bound (contrast s) a)).trans ?_
  apply sq_le_sq.mpr
  exact Real.abs_sin_le_abs.trans (by
    rw [abs_mul,abs_of_nonneg a]
    exact q.trans (le_abs_self _))

#print axioms calibrated
#print axioms strength_formula
#print axioms interaction_error
#print axioms robust_membership
#print axioms interaction_minimax
#print axioms hidden_interaction

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
