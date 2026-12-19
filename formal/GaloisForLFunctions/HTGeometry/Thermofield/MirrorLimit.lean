import GaloisForLFunctions.HTGeometry.Thermofield.OperatorMirrors

/-!
# Simultaneous low-temperature limits of Gibbs mirrors

An observable is varied in a fixed basis and tested against several spectra.
The inverse temperature is −2 log t. The original observable is one of the
channels. All other channels are transposed opposite-copy representatives.

The largest positive energy drop from i to j among the spectra determines
the normalization of entry ij. This gives an integral directed distance.
Every such distance occurs. At zero the joint limit carries the distance
algebra product, with a term for exactly the intermediate points on a
shortest path. No common ordering of the energy levels is required.
-/

open Filter Topology
open scoped Matrix BigOperators

namespace GaloisForLFunctions.HTGeometry.Thermofield

open _root_.HTGeometry

noncomputable section

namespace MirrorLimit

variable {ι κ : Type*}

/-- A directed distance allowing distinct states at distance zero. -/
def Directed (d : ι → ι → ℕ) : Prop :=
  (∀ i, d i i = 0) ∧ ∀ i j k, d i k ≤ d i j + d j k

/-- All spectral differences fit under d, and each positive entry is attained. -/
def Presents (r : κ → ι → ℕ) (d : ι → ι → ℕ) : Prop :=
  ∀ i j, (∀ a, r a i ≤ d i j + r a j) ∧
    (d i j = 0 ∨ ∃ a, r a i = d i j + r a j)

variable {r : κ → ι → ℕ} {d : ι → ι → ℕ}

theorem Presents.directed (h : Presents r d) : Directed d := by
  constructor
  · intro i
    rcases (h i i).2 with h0 | ⟨a, ha⟩
    · exact h0
    · omega
  · intro i j k
    rcases (h i k).2 with h0 | ⟨a, ha⟩
    · omega
    · have := (h i j).1 a
      have := (h j k).1 a
      omega

/-- Taking the columns as spectra realizes every directed distance. -/
theorem Directed.columns (h : Directed d) :
    Presents (fun a i => d i a) d := by
  intro i j
  exact ⟨fun a => h.2 i j a, Or.inr ⟨j, by simp [h.1 j]⟩⟩

/-- The entrywise positive part of the largest drop. -/
def distance [Fintype κ] (r : κ → ι → ℕ) (i j : ι) : ℕ :=
  Finset.univ.sup fun a => r a i - r a j

theorem presents_distance [Fintype κ] (r : κ → ι → ℕ) :
    Presents r (distance r) := by
  intro i j
  constructor
  · intro a
    exact Nat.sub_le_iff_le_add.mp
      (Finset.le_sup (f := fun b => r b i - r b j) (Finset.mem_univ a))
  · by_cases h : distance r i j = 0
    · exact Or.inl h
    · have hne : (Finset.univ : Finset κ).Nonempty := by
        by_contra hn
        rw [Finset.not_nonempty_iff_eq_empty] at hn
        exact h (by simp [distance, hn])
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup _ hne (fun b => r b i - r b j)
      change distance r i j = r a i - r a j at ha
      exact Or.inr ⟨a, by omega⟩

theorem Presents.eq_distance [Fintype κ] (h : Presents r d) :
    d = distance r := by
  funext i j
  apply le_antisymm
  · rcases (h i j).2 with h0 | ⟨a, ha⟩
    · omega
    · have := (presents_distance r i j).1 a
      omega
  · exact Finset.sup_le fun a _ => Nat.sub_le_iff_le_add.mpr ((h i j).1 a)

/-- The original channel is indexed by none. -/
def weight (r : κ → ι → ℕ) (d : ι → ι → ℕ) : Option κ → ι → ι → ℕ
  | none, i, j => d i j
  | some a, i, j => d i j + r a j - r a i

theorem Presents.visible (h : Presents r d) (i j : ι) :
    ∃ q, weight r d q i j = 0 := by
  rcases (h i j).2 with h0 | ⟨a, ha⟩
  · exact ⟨none, h0⟩
  · exact ⟨some a, Nat.sub_eq_zero_of_le ha.ge⟩

/-- The order of vanishing of a composition in normalized coordinates. -/
def excess (d : ι → ι → ℕ) (i j k : ι) := d i j + d j k - d i k

theorem Presents.add_weight (h : Presents r d) (q : Option κ) (i j k : ι) :
    weight r d q i j + weight r d q j k = weight r d q i k + excess d i j k := by
  have ht := h.directed.2 i j k
  unfold excess
  cases q with
  | none => simp only [weight]; omega
  | some a =>
    have := (h i j).1 a
    have := (h j k).1 a
    have := (h i k).1 a
    simp only [weight]
    omega

/-- A product survives precisely when both factors are visible in a single channel. -/
theorem Presents.between (h : Presents r d) (i j k : ι) :
    d i j + d j k = d i k ↔
      ∃ q, weight r d q i j = 0 ∧ weight r d q j k = 0 := by
  have ht := h.directed.2 i j k
  constructor
  · intro e
    obtain ⟨q, hq⟩ := h.visible i k
    have hw := h.add_weight q i j k
    rw [hq, excess, e, Nat.sub_self] at hw
    exact ⟨q, by omega, by omega⟩
  · rintro ⟨q, hf, hg⟩
    have hw := h.add_weight q i j k
    unfold excess at hw
    omega

/-- The coordinates of the joint observable after the necessary rescaling. -/
def chart (r : κ → ι → ℕ) (d : ι → ι → ℕ) (t : ℝ) (X : Matrix ι ι ℂ)
    (q : Option κ) : Matrix ι ι ℂ :=
  fun i j => (t : ℂ) ^ weight r d q i j * X i j

theorem Presents.injective (h : Presents r d) (t : ℝ) :
    Function.Injective (chart r d t) := by
  intro X Y e
  apply Matrix.ext
  intro i j
  obtain ⟨q, hq⟩ := h.visible i j
  simpa only [chart, hq, pow_zero, one_mul] using
    congrArg (fun P : Option κ → Matrix ι ι ℂ => P q i j) e

variable [Fintype ι]

/-- Multiplication of normalized operators for all t, including zero. -/
def compose (d : ι → ι → ℕ) (t : ℝ) (X Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i k => ∑ j, (t : ℂ) ^ excess d i j k * (X i j * Y j k)

theorem Presents.chart_mul (h : Presents r d) (t : ℝ) (X Y : Matrix ι ι ℂ) (q : Option κ) :
    chart r d t (compose d t X Y) q = chart r d t X q * chart r d t Y q := by
  apply Matrix.ext
  intro i k
  simp only [Matrix.mul_apply, chart, compose, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc, ← pow_add, ← h.add_weight, pow_add]
  ring

theorem Directed.assoc (h : Directed d) (t : ℝ) (X Y Z : Matrix ι ι ℂ) :
    compose d t (compose d t X Y) Z = compose d t X (compose d t Y Z) := by
  apply h.columns.injective t
  funext q
  simp only [h.columns.chart_mul, Matrix.mul_assoc]

/-- At zero the surviving terms give the product in the distance algebra. -/
theorem Directed.geodesic (h : Directed d) (X Y : Matrix ι ι ℂ) (i k : ι) :
    compose d 0 X Y i k =
      ∑ j, if d i j + d j k = d i k then X i j * Y j k else 0 := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : d i j + d j k = d i k
  · simp [excess, e]
  · have ht := h.2 i j k
    have hp : excess d i j k ≠ 0 := by unfold excess; omega
    simp only [e, if_false, Complex.ofReal_zero, zero_pow hp, zero_mul]

omit [Fintype ι] in
/-- A single spectrum leaves exactly the intermediates between the endpoint levels. -/
theorem between_one (s : ι → ℕ) (i j k : ι) :
    let d := fun a b => s a - s b
    d i j + d j k = d i k ↔ (s i ≤ s j ∧ s j ≤ s k) ∨ (s k ≤ s j ∧ s j ≤ s i) := by
  dsimp only
  omega

variable [Nonempty ι]

/-- Transpose the mirrors back to the indexing of the original observable. -/
def channel (r : κ → ι → ℕ) (t : ℝ) (A : Matrix ι ι ℂ) :
    Option κ → Matrix ι ι ℂ
  | none => A
  | some a => (mirror (-2 * Real.log t) (fun i => r a i) A)ᵀ

omit [Nonempty ι] in
private theorem amplitude_power {t : ℝ} (ht : 0 < t) (s : ι → ℕ) (i : ι) :
    Real.sqrt (finiteGibbsStateWeight (-2 * Real.log t) (fun j => s j) i) =
      t ^ s i / Real.sqrt (finiteGibbsPartition (-2 * Real.log t) (fun j => s j)) := by
  have he : Real.exp (-(-2 * Real.log t) * (s i : ℝ)) = (t ^ s i)^2 := by
    rw [show -(-2 * Real.log t) * (s i : ℝ) =
      (s i : ℝ) * Real.log t + (s i : ℝ) * Real.log t by ring,
      Real.exp_add, Real.exp_nat_mul, Real.exp_log ht, sq]
  rw [finiteGibbsStateWeight, he, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (pow_nonneg ht.le _)]

theorem channel_some {t : ℝ} (ht : 0 < t) (r : κ → ι → ℕ) (A : Matrix ι ι ℂ)
    (a : κ) (i j : ι) :
    channel r t A (some a) i j = (t : ℂ) ^ r a j / (t : ℂ) ^ r a i * A i j := by
  have hZ := (Real.sqrt_pos.mpr
    (finiteGibbsPartition_pos (-2 * Real.log t) (fun k => (r a k : ℝ)))).ne'
  simp only [channel, Matrix.transpose_apply, mirror, amplitude_power ht, ← Complex.ofReal_div,
    div_div_div_cancel_right₀ hZ]
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow]

/-- The physical observable in terms of the normalized data. -/
def operator (d : ι → ι → ℕ) (t : ℝ) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j => (t : ℂ)^d i j * X i j

def normal (d : ι → ι → ℕ) (t : ℝ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j => A i j / (t : ℂ)^d i j

omit [Fintype ι] [Nonempty ι] in
theorem operator_normal {t : ℝ} (ht : 0 < t) (d : ι → ι → ℕ) (A : Matrix ι ι ℂ) :
    operator d t (normal d t A) = A := by
  apply Matrix.ext
  intro i j
  exact mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne'))

theorem Presents.channel_operator (h : Presents r d) {t : ℝ} (ht : 0 < t)
    (X : Matrix ι ι ℂ) :
    channel r t (operator d t X) = chart r d t X := by
  funext q
  cases q with
  | none => rfl
  | some a =>
    apply Matrix.ext
    intro i j
    rw [channel_some ht]
    simp only [operator, chart, weight, pow_sub₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')
      ((h i j).1 a), pow_add, div_eq_mul_inv]
    ring

theorem Presents.channel_normal (h : Presents r d) {t : ℝ} (ht : 0 < t)
    (A : Matrix ι ι ℂ) :
    channel r t A = chart r d t (normal d t A) := by
  rw [← h.channel_operator ht, operator_normal ht]

/-- Exact unit of boundedness, independent of the number of spectra. -/
theorem Presents.bound (h : Presents r d) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (A : Matrix ι ι ℂ) (i j : ι) (M : ℝ) :
    (∀ q, ‖channel r t A q i j‖ ≤ M) ↔ ‖A i j‖ ≤ M * t ^ d i j := by
  rw [h.channel_normal ht]
  have hh : ‖normal d t A i j‖ ≤ M ↔ ‖A i j‖ ≤ M * t ^ d i j := by
    simp only [normal, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht, div_le_iff₀ (pow_pos ht _)]
  rw [← hh]
  constructor
  · intro H
    obtain ⟨q, hq⟩ := h.visible i j
    simpa only [chart, hq, pow_zero, one_mul] using H q
  · intro H q
    simp only [chart, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.le ht')).trans H

/-- A proposed joint limit of the physical channels. -/
def HasLimit (r : κ → ι → ℕ) (A : ℝ → Matrix ι ι ℂ) (P : Option κ → Matrix ι ι ℂ) : Prop :=
  ∀ q i j, Tendsto (fun t => channel r t (A t) q i j) (𝓝[>] (0:ℝ)) (𝓝 (P q i j))

/-- Joint convergence is exactly convergence of the normalized entries. -/
theorem Presents.limit_iff (h : Presents r d) (A : ℝ → Matrix ι ι ℂ)
    (P : Option κ → Matrix ι ι ℂ) :
    HasLimit r A P ↔ ∃ X, P = chart r d 0 X ∧
      ∀ i j, Tendsto (fun t => normal d t (A t) i j) (𝓝[>] (0:ℝ)) (𝓝 (X i j)) := by
  have scaled (X : Matrix ι ι ℂ)
      (hx : ∀ i j, Tendsto (fun t => normal d t (A t) i j) (𝓝[>] (0:ℝ)) (𝓝 (X i j))) :
      HasLimit r A (chart r d 0 X) := by
    intro q i j
    have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0:ℝ)) (𝓝 ((0:ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply ((ht.pow (weight r d q i j)).mul (hx i j)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [h.channel_normal (Set.mem_Ioi.mp ht)]
    rfl
  constructor
  · intro hp
    choose q hq using h.visible
    let X : Matrix ι ι ℂ := fun i j => P (q i j) i j
    have hx (i j : ι) :
        Tendsto (fun t => normal d t (A t) i j) (𝓝[>] (0:ℝ)) (𝓝 (X i j)) := by
      apply (hp (q i j) i j).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [h.channel_normal (Set.mem_Ioi.mp ht)]
      simp only [chart, hq, pow_zero, one_mul]
    refine ⟨X, ?_, hx⟩
    funext a
    exact Matrix.ext fun i j => tendsto_nhds_unique (hp a i j) (scaled X hx a i j)
  · rintro ⟨X, rfl, hx⟩
    exact scaled X hx

/-- The whole fibre is realized. Its normalized coordinates are unique. -/
theorem Presents.fibre (h : Presents r d) (P : Option κ → Matrix ι ι ℂ) :
    (∃ A, HasLimit r A P) ↔ ∃! X, P = chart r d 0 X := by
  constructor
  · rintro ⟨A, ha⟩
    obtain ⟨X, he, _⟩ := (h.limit_iff A P).mp ha
    exact ⟨X, he, fun Y hy => h.injective 0 (hy.symm.trans he)⟩
  · rintro ⟨X, rfl, _⟩
    refine ⟨fun t => operator d t X, (h.limit_iff _ _).mpr ⟨X, rfl, ?_⟩⟩
    intro i j
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne'
    simp only [normal, operator, mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]

/-- Single-channel zeros and pairwise agreement are sufficient to glue entries. -/
def Compatible (r : κ → ι → ℕ) (d : ι → ι → ℕ) (P : Option κ → Matrix ι ι ℂ) : Prop :=
  (∀ q i j, weight r d q i j ≠ 0 → P q i j = 0) ∧
  ∀ p q i j, weight r d p i j = 0 → weight r d q i j = 0 → P p i j = P q i j

theorem Presents.compatible_iff (h : Presents r d) (P : Option κ → Matrix ι ι ℂ) :
    Compatible r d P ↔ ∃ A, HasLimit r A P := by
  rw [h.fibre]
  constructor
  · rintro ⟨hz, he⟩
    choose p hp using h.visible
    let X : Matrix ι ι ℂ := fun i j => P (p i j) i j
    have e : P = chart r d 0 X := by
      funext q
      apply Matrix.ext
      intro i j
      by_cases hw : weight r d q i j = 0
      · simpa only [chart, hw, pow_zero, one_mul, X] using he q (p i j) i j hw (hp i j)
      · simp only [chart, Complex.ofReal_zero, zero_pow hw, zero_mul, hz q i j hw]
    exact ⟨X, e, fun Y hy => h.injective 0 (hy.symm.trans e)⟩
  · rintro ⟨X, rfl, _⟩
    constructor
    · intro q i j hw
      simp only [chart, Complex.ofReal_zero, zero_pow hw, zero_mul]
    · intro p q i j hp hq
      simp only [chart, hp, hq]

end MirrorLimit

end

end GaloisForLFunctions.HTGeometry.Thermofield
