import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Crossing
import GaloisForLFunctions.RHTower.RouteEWeightedHallProjectionDuality

/-!
# Simultaneous maximality for fixed marginals

For every block orient its membership test toward the side needing mass.
The resulting implications define a preorder. Every upward-closed set must gain
mass or stay level. These tests are sufficient by weighted Hall on the positive
supports. No optimization over couplings remains in the criterion.
-/

open scoped Classical NNReal
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Consensus

open _root_.HTGeometry _root_.RHTower Finset

variable {X I K : Type*} [Fintype X] {H : Set (Set X)} {u v : X → ℝ≥0} {x y z : X}

/-- The pointwise implications forced by maximality on each block. A tie
requires both directions. -/
def Permits (H : Set (Set X)) (u v : X → ℝ≥0) (x y : X) : Prop :=
  ∀ s ∈ H, (part s u ≤ part s v → x ∈ s → y ∈ s) ∧
    (part s v ≤ part s u → y ∈ s → x ∈ s)

theorem permits_self (H : Set (Set X)) (u v : X → ℝ≥0) (x : X) :
    Permits H u v x x :=
  fun _ _ => ⟨fun _ => id, fun _ => id⟩

theorem Permits.trans (h : Permits H u v x y) (k : Permits H u v y z) :
    Permits H u v x z :=
  fun s hs => ⟨fun e m => (k s hs).1 e ((h s hs).1 e m),
    fun e m => (h s hs).2 e ((k s hs).2 e m)⟩

/-- The full intersection of the agreement faces consists exactly of the plans
supported on the preorder. -/
theorem support_iff (γ : FiniteNNCoupling u v) :
    (∀ s ∈ H, Full γ s) ↔ ∀ x y, γ.plan x y ≠ 0 → Permits H u v x y := by
  constructor
  · intro all x y nz s hs
    have k := all s hs
    constructor
    · intro e i
      by_contra n
      exact nz ((outgoing γ s).2.mp (k.trans (min_eq_left e)) x i y n)
    intro e i
    by_contra n
    exact nz ((incoming γ s).2.mp (k.trans (min_eq_right e)) x n y (not_not_intro i))
  intro all s hs
  rw [full_iff]
  rcases le_total (part s u) (part s v) with h | h
  · left
    intro x m y n
    by_contra nz
    exact n ((all x y nz s hs).1 h m)
  right
  intro x m y n
  by_contra nz
  exact m ((all x y nz s hs).2 h (not_not.mp n))

/-- Every region closed under the unary implications must have space for its mass. -/
def CutTest (H : Set (Set X)) (u v : X → ℝ≥0) : Prop :=
  ∀ s : Set X, (∀ x ∈ s, ∀ y, Permits H u v x y → y ∈ s) → part s u ≤ part s v

theorem necessary (γ : FiniteNNCoupling u v) (h : ∀ s ∈ H, Full γ s) :
    CutTest H u v := by
  intro s k
  have no_exit : Closed γ s := by
    intro x m y n
    by_contra nz
    exact n (k x m y ((support_iff γ).mp h x y nz))
  exact ((outgoing γ s).2.mpr no_exit).ge.trans (incoming γ s).1

private abbrev Active (u : X → ℝ≥0) := {x : X // 0 < u x}

/-- Summing on the positive support is exact when the extended function vanishes outside. -/
private theorem sum_active (u : X → ℝ≥0) (p : Active u → ℝ≥0) (q : X → ℝ≥0)
    (outside : ∀ x, ¬0 < u x → q x = 0) (inside : ∀ x, p x = q x.val) :
    ∑ x, p x = ∑ x, q x :=
  Fintype.sum_of_injective Subtype.val Subtype.val_injective p q
    (fun x h => outside x fun k => h ⟨⟨x, k⟩, rfl⟩) inside

private theorem active_mass (u : X → ℝ≥0) :
    ∑ x : Active u, u x.val = nnProfileMass u :=
  sum_active u _ _ (fun _ n => le_antisymm (le_of_not_gt n) zero_le) fun _ => rfl

private theorem active_part (u : X → ℝ≥0) (s : Set X) :
    part s u = ∑ x : Active u with x.val ∈ s, u x.val := by
  rw [sum_filter]
  symm
  refine sum_active u _ (fun x => if x ∈ s then u x else 0) ?_ (fun _ => rfl)
  intro x n
  simp [show u x = 0 from le_antisymm (le_of_not_gt n) zero_le]

private def targets (H : Set (Set X)) (u v : X → ℝ≥0) (x : Active u) : Finset (Active v) :=
  univ.filter (fun y => Permits H u v x.val y.val)

private theorem compare_part {A : Finset (Active u)} {B : Finset (Active v)} (s : Set X)
    (le : part s u ≤ part s v) (source : ∀ x ∈ A, x.val ∈ s)
    (target : ∀ y, y ∈ B ↔ y.val ∈ s) :
    ∑ x ∈ A, u x.val ≤ ∑ y ∈ B, v y.val := by
  have src : A ⊆ univ.filter (fun x : Active u => x.val ∈ s) :=
    fun _ k => mem_filter.mpr ⟨mem_univ _, source _ k⟩
  have tgt : B = univ.filter (fun y : Active v => y.val ∈ s) := by
    ext y
    rw [target, mem_filter, and_iff_right (mem_univ _)]
  rw [tgt, ← active_part v s]
  apply le_trans _ le
  rw [active_part u s]
  exact sum_le_sum_of_subset_of_nonneg src fun _ _ _ => zero_le

/-- The upward closure of a set has exactly its allowed target neighbourhood. -/
private theorem hall_bound (h : CutTest H u v) (A : Finset (Active u)) :
    ∑ x ∈ A, u x.val ≤ ∑ y ∈ A.biUnion (targets H u v), v y.val := by
  let s := {y | ∃ x ∈ A, Permits H u v x.val y}
  have m : ∀ x ∈ s, ∀ y, Permits H u v x y → y ∈ s := by
    rintro x ⟨a, k, r⟩ y l
    exact ⟨a, k, r.trans l⟩
  apply compare_part s (h s m)
  · exact fun x k => ⟨x, k, permits_self _ _ _ _⟩
  intro y
  simp only [mem_biUnion, targets, mem_filter, mem_univ, true_and, s, Set.mem_setOf_eq]

private def relation (h : CutTest H u v) : RouteEHallRelation (Active u) (Active v) where
  neighbors := targets H u v
  neighbors_nonempty x := by
    have k := hall_bound h {x}
    rw [sum_singleton] at k
    obtain ⟨y, p⟩ := nonempty_of_sum_ne_zero (ne_of_gt (lt_of_lt_of_le x.property k))
    obtain ⟨z, hz, l⟩ := mem_biUnion.mp p
    exact ⟨y, mem_singleton.mp hz ▸ l⟩

private def normalized (m : nnProfileMass u = nnProfileMass v)
    (p : 0 < (nnProfileMass u : ℝ)) : RouteEHallANOVAData (Active u) (Active v) where
  sourceLaw x := (u x.val : ℝ) * (nnProfileMass u : ℝ)⁻¹
  targetLaw y := (v y.val : ℝ) * (nnProfileMass u : ℝ)⁻¹
  source_pos x := mul_pos (NNReal.coe_pos.mpr x.property) (inv_pos.mpr p)
  target_pos y := mul_pos (NNReal.coe_pos.mpr y.property) (inv_pos.mpr p)
  source_sum := by rw [← sum_mul, ← NNReal.coe_sum, active_mass, mul_inv_cancel₀ (ne_of_gt p)]
  target_sum := by
    rw [← sum_mul, ← NNReal.coe_sum, active_mass, ← m, mul_inv_cancel₀ (ne_of_gt p)]

private theorem normalized_hall (m : nnProfileMass u = nnProfileMass v)
    (p : 0 < (nnProfileMass u : ℝ)) (h : CutTest H u v) :
    RouteEHallRelation.WeightedHall (normalized m p) (relation h) := by
  intro A
  change (∑ x ∈ A, (u x.val : ℝ) * (nnProfileMass u : ℝ)⁻¹) ≤
    ∑ y ∈ A.biUnion (targets H u v), (v y.val : ℝ) * (nnProfileMass u : ℝ)⁻¹
  rw [← sum_mul, ← sum_mul, ← NNReal.coe_sum, ← NNReal.coe_sum]
  exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hall_bound h A)) (inv_pos.mpr p).le

/-- Apply the finite weighted Hall theorem only after removing all null rows and columns. -/
private theorem active_plan (m : nnProfileMass u = nnProfileMass v)
    (p : 0 < (nnProfileMass u : ℝ)) (h : CutTest H u v) :
    ∃ P : Active u → Active v → ℝ≥0, (∀ x, ∑ y, P x y = u x.val) ∧
      (∀ y, ∑ x, P x y = v y.val) ∧
      ∀ x y, P x y ≠ 0 → Permits H u v x.val y.val := by
  let R := relation h
  obtain ⟨Q, hQ, out⟩ :=
    RouteEHallRelation.exactTransport_of_weightedHall (normalized m p) R
      (normalized_hall m p h)
  let P (x : Active u) (y : Active v) : ℝ≥0 :=
    ⟨(u x.val : ℝ) * Q x y, mul_nonneg (NNReal.coe_nonneg _) (R.rawKernel_nonneg hQ x y)⟩
  refine ⟨P, ?_, ?_, ?_⟩
  · intro x
    apply NNReal.eq
    rw [NNReal.coe_sum]
    change (∑ y, (u x.val : ℝ) * Q x y) = (u x.val : ℝ)
    rw [← mul_sum, R.rawKernel_row_sum hQ, mul_one]
  · intro y
    apply NNReal.eq
    apply mul_right_cancel₀ (inv_ne_zero (ne_of_gt p))
    rw [NNReal.coe_sum, sum_mul]
    refine Eq.trans ?_ (out y)
    apply sum_congr rfl
    intro x _
    exact mul_right_comm (u x.val : ℝ) (Q x y) (nnProfileMass u : ℝ)⁻¹
  intro x y k
  by_contra l
  have n : y ∉ R.neighbors x := fun e => l (mem_filter.mp e).2
  apply k
  apply NNReal.eq
  change (u x.val : ℝ) * Q x y = (0 : ℝ)
  rw [R.rawKernel_eq_zero_of_not_neighbor hQ x y n, mul_zero]

/-- Null rows and columns have a unique extension by zero. -/
private theorem extend_plan (P : Active u → Active v → ℝ≥0)
    (row : ∀ x, ∑ y, P x y = u x.val) (col : ∀ y, ∑ x, P x y = v y.val)
    (support : ∀ x y, P x y ≠ 0 → Permits H u v x.val y.val) :
    ∃ γ : FiniteNNCoupling u v, ∀ s ∈ H, Full γ s := by
  let q (x y : X) : ℝ≥0 :=
    if hx : 0 < u x then if hy : 0 < v y then P ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0
  have agree (x : Active u) (y : Active v) : P x y = q x.val y.val := by
    simp [q, x.property, y.property]
  have rows (x : X) : ∑ y, q x y = u x := by
    by_cases e : 0 < u x
    · exact (sum_active v (P ⟨x, e⟩) (q x) (fun y n => by simp [q, n])
        (agree ⟨x, e⟩)).symm.trans (row ⟨x, e⟩)
    simp [q, show u x = 0 from le_antisymm (le_of_not_gt e) zero_le]
  have cols (y : X) : ∑ x, q x y = v y := by
    by_cases e : 0 < v y
    · exact (sum_active u (fun x => P x ⟨y, e⟩) (fun x => q x y)
        (fun x n => by simp [q, n]) (fun x => agree x ⟨y, e⟩)).symm.trans (col ⟨y, e⟩)
    simp [q, show v y = 0 from le_antisymm (le_of_not_gt e) zero_le]
  let γ : FiniteNNCoupling u v := ⟨q, rows, cols⟩
  refine ⟨γ, (support_iff γ).mpr ?_⟩
  intro x y n
  change q x y ≠ 0 at n
  by_cases hx : 0 < u x
  · by_cases hy : 0 < v y
    · exact support ⟨x, hx⟩ ⟨y, hy⟩ (fun k => n ((agree ⟨x, hx⟩ ⟨y, hy⟩).symm.trans k))
    simp [q, hy] at n
  simp [q, hx] at n

theorem sufficient (m : nnProfileMass u = nnProfileMass v) (h : CutTest H u v) :
    ∃ γ : FiniteNNCoupling u v, ∀ s ∈ H, Full γ s := by
  by_cases k : nnProfileMass u = 0
  · have l (w : X → ℝ≥0) (e : nnProfileMass w = 0) (x : X) : w x = 0 :=
      (sum_eq_zero_iff_of_nonneg fun _ _ => zero_le).mp e x (mem_univ _)
    let γ : FiniteNNCoupling u v :=
      ⟨fun _ _ => 0, fun x => by rw [sum_const_zero, l u k x],
        fun y => by rw [sum_const_zero, l v (m.symm.trans k) y]⟩
    exact ⟨γ, (support_iff γ).mpr (fun _ _ nz => (nz rfl).elim)⟩
  obtain ⟨P, row, col, support⟩ := active_plan m (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr k)) h
  exact extend_plan P row col support

variable [Fintype K] [DecidableEq K] {F : I → X → K}

/-- Exact criterion with no support, positivity, normalization or hierarchy assumptions. -/
theorem fixed_iff :
    Simultaneous F u v ↔ nnProfileMass u = nnProfileMass v ∧ CutTest (blocks F) u v := by
  rw [by_blocks]
  constructor
  · rintro ⟨γ, h⟩
    refine ⟨?_, necessary γ h⟩
    calc
      nnProfileMass u = ∑ x, ∑ y, γ.plan x y := sum_congr rfl fun x _ => (γ.row x).symm
      _ = ∑ y, ∑ x, γ.plan x y := sum_comm
      _ = nnProfileMass v := sum_congr rfl fun y _ => γ.col y
  exact fun h => sufficient h.1 h.2

/-- When the marginals agree in total, failure has a single region as certificate. -/
theorem obstruction (m : nnProfileMass u = nnProfileMass v) :
    ¬Simultaneous F u v ↔
      ∃ s : Set X, (∀ x ∈ s, ∀ y, Permits (blocks F) u v x y → y ∈ s) ∧
        part s v < part s u := by
  rw [fixed_iff, and_iff_right m, CutTest]
  constructor
  · intro n
    by_contra k
    exact n fun s hs => le_of_not_gt fun e => k ⟨s, hs, e⟩
  rintro ⟨s, hs, e⟩ all
  exact (not_le.mpr e) (all s hs)

#print axioms support_iff
#print axioms sufficient
#print axioms fixed_iff
#print axioms obstruction

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Consensus
