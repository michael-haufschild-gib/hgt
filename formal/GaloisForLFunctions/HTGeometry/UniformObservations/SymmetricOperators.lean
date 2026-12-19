import GaloisForLFunctions.HTGeometry.UniformObservations.Sectors

/-!
# All linear operators respecting the observations

The stabilizer orbits of pairs give the kernels invariant under simultaneous
relabelling. Divisor inversion expands each such kernel in the averages and
then in mutually orthogonal sectors. Thus these kernels form a commutative
algebra and each sector has just one scalar per operator.
-/

open Finset Matrix
open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations

variable {X : Type*}

/-- Simultaneous permutation of the rows and columns preserves the kernel. -/
def Invariant (C : Set (Setoid X)) (M : Matrix X X ℂ) : Prop :=
  ∀ e, Symmetry C e → ∀ x y, M (e x) (e y) = M x y

variable [Fintype X]

def spectral (T : Table X) (w : ℕ → ℂ) : Matrix X X ℂ :=
  ∑ d ∈ (Fintype.card X).divisors, w d • sector T d

variable [Nonempty X] {T : Table X} {M N : Matrix X X ℂ} {i : ℕ}

theorem Optimal.invariant_iff_loss (h : Optimal T) (M : Matrix X X ℂ) :
    Invariant (readings T) M ↔ ∃ b : ℕ → ℂ, ∀ x y, M x y = b (loss T x y) := by
  constructor
  · intro inv
    have const (x y a c : X) (eq : loss T x y = loss T a c) : M x y = M a c := by
      obtain ⟨e, ex, he⟩ := h.homogeneous x a
      have se : Symmetry (readings T) e := by
        rintro _ ⟨i, hi, rfl⟩
        exact he i hi.dvd_card
      have l := (h.preserve_loss se x y).trans eq
      rw [ex] at l
      obtain ⟨k, sk, ka, ky⟩ := (h.stabilizer_orbit a _ _).mp l
      have a1 := inv e se x y
      have a2 := inv k sk a (e y)
      rw [ex] at a1
      rw [ka, ky] at a2
      exact a1.symm.trans a2.symm
    have get (d : ℕ) : ∃ b : ℂ, ∀ x y, loss T x y = d → M x y = b := by
      by_cases yes : ∃ x y, loss T x y = d
      · obtain ⟨x, y, rfl⟩ := yes
        exact ⟨M x y, fun a c eq => const a c x y eq⟩
      · exact ⟨0, fun x y eq => (yes ⟨x,y,eq⟩).elim⟩
    choose b hb using get
    exact ⟨b, fun x y => hb _ x y rfl⟩
  · rintro ⟨b, hb⟩ e he x y
    rw [hb, hb, h.preserve_loss he]

private theorem filter_complements {n r : ℕ} (hn : n ≠ 0) (hr : r ∣ n) :
    (n.divisors.filter fun d => r ∣ n / d) = (n / r).divisors := by
  have nd := Nat.div_dvd_of_dvd hr
  have n0 := (Nat.pos_of_dvd_of_pos nd (Nat.pos_of_ne_zero hn)).ne'
  ext d
  rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors, and_iff_left hn, and_iff_left n0]
  constructor
  · rintro ⟨hd, p⟩
    rwa [Nat.dvd_div_iff_mul_dvd hr, mul_comm, ← Nat.dvd_div_iff_mul_dvd hd]
  · intro p
    have hd := dvd_trans p nd
    exact ⟨hd, by rwa [Nat.dvd_div_iff_mul_dvd hd, mul_comm, ← Nat.dvd_div_iff_mul_dvd hr]⟩

/-- Expansion in the averaging operators. Complementing the index reverses refinement. -/
theorem Optimal.averages_span (h : Optimal T) (inv : Invariant (readings T) M) :
    ∃ b : ℕ → ℂ, M = ∑ i ∈ (Fintype.card X).divisors, b i • visible T i := by
  obtain ⟨f, hf⟩ := (h.invariant_iff_loss M).mp inv
  let n := Fintype.card X
  let a := fun d => f (n / d)
  refine ⟨fun d => isolate a d * ((n / d : ℕ) : ℂ), ?_⟩
  ext x y
  have hl := h.loss_dvd x y
  have hn : 0 < n := Fintype.card_pos
  rw [Matrix.sum_apply, hf]
  calc
    _ = ∑ i ∈ (n / loss T x y).divisors, isolate a i := by
      rw [sum_isolate a (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hl) hn).ne']
      exact (congrArg f (Nat.div_div_self hl hn.ne')).symm
    _ = _ := by
      rw [← filter_complements hn.ne' hl, sum_filter]
      refine sum_congr rfl fun i hi => ?_
      have hd := Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hi).1
      have hnz : ((n/i : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hd hn).ne'
      rw [visible, average, smul_smul]
      simp only [Matrix.smul_apply, smul_eq_mul, incidence, Matrix.of_apply, h.rel_iff hd]
      change (if loss T x y ∣ n/i then isolate a i else 0) =
        isolate a i * ((n/i : ℕ) : ℂ) * ((n/i : ℕ) : ℂ)⁻¹ *
          (if loss T x y ∣ n/i then 1 else 0)
      rw [mul_assoc (isolate a i), mul_inv_cancel₀ hnz, mul_one, mul_ite, mul_one, mul_zero]

theorem Optimal.spectral_sector (h : Optimal T) (w : ℕ → ℂ) (hi : i ∣ Fintype.card X) :
    spectral T w * sector T i = w i • sector T i := by
  rw [spectral, Matrix.sum_mul, sum_eq_single_of_mem i (Nat.mem_divisors.mpr
    ⟨hi, Fintype.card_ne_zero⟩)]
  · rw [Matrix.smul_mul, h.sector_idempotent hi]
  · intro j hj ne
    rw [Matrix.smul_mul, h.sector_mul (Nat.mem_divisors.mp hj).1 hi, if_neg ne, smul_zero]

theorem Optimal.spectral_injective (h : Optimal T) (w v : ℕ → ℂ) :
    spectral T w = spectral T v ↔ ∀ i, i ∣ Fintype.card X → w i = v i := by
  constructor
  · intro eq i hi
    apply smul_left_injective ℂ (sector_ne_zero T hi)
    exact (h.spectral_sector w hi).symm.trans
      ((congrArg (· * sector T i) eq).trans (h.spectral_sector v hi))
  · intro hv
    exact sum_congr rfl fun i hi => by rw [hv _ (Nat.mem_divisors.mp hi).1]

theorem Optimal.invariant_sector (h : Optimal T) (hi : i ∣ Fintype.card X) :
    Invariant (readings T) (sector T i) := by
  intro e he x y
  apply divisor_ext (f := fun d => sector T d (e x) (e y)) (g := fun d => sector T d x y)
    (h.uniform hi).pos.ne'
  intro d hd
  have hd0 := (h.uniform (dvd_trans hd hi)).pos.ne'
  have hc := Nat.div_dvd_of_dvd (dvd_trans hd hi)
  have symm := he _ ⟨_, h.uniform hc, rfl⟩ x y
  rw [← Matrix.sum_apply, ← Matrix.sum_apply, sector_sum T hd0]
  simp only [visible, average, incidence, Matrix.smul_apply, Matrix.of_apply, symm]

theorem Optimal.invariant_spectral (h : Optimal T) (w : ℕ → ℂ) :
    Invariant (readings T) (spectral T w) := by
  intro e he x y
  rw [spectral, Matrix.sum_apply, Matrix.sum_apply]
  exact sum_congr rfl fun i hi => by
    rw [Matrix.smul_apply, Matrix.smul_apply, h.invariant_sector (Nat.mem_divisors.mp hi).1 e he]

theorem Optimal.invariant_iff_spectral (h : Optimal T) (M : Matrix X X ℂ) :
    Invariant (readings T) M ↔ ∃ w : ℕ → ℂ, M = spectral T w := by
  refine ⟨fun inv => ?_, ?_⟩
  · obtain ⟨b, e⟩ := h.averages_span inv
    let w := fun i => ∑ d ∈ (Fintype.card X).divisors, if i ∣ d then b d else 0
    have eigen (i : ℕ) (hi : i ∣ Fintype.card X) : M * sector T i = w i • sector T i := by
      rw [e, Matrix.sum_mul]
      unfold w
      rw [Finset.sum_smul]
      refine sum_congr rfl fun d hd => ?_
      rw [Matrix.smul_mul, h.visible_sector (Nat.mem_divisors.mp hd).1 hi, smul_ite, ite_smul,
        smul_zero, zero_smul]
    refine ⟨w, ?_⟩
    calc
      M = M * ∑ i ∈ (Fintype.card X).divisors, sector T i := by rw [h.resolution, Matrix.mul_one]
      _ = spectral T w := by
        rw [Matrix.mul_sum]
        exact sum_congr rfl fun i hi => eigen i (Nat.mem_divisors.mp hi).1
  · rintro ⟨w, rfl⟩
    exact h.invariant_spectral w

theorem Optimal.spectral_mul (h : Optimal T) (w v : ℕ → ℂ) :
    spectral T w * spectral T v = spectral T (fun i => w i * v i) := by
  unfold spectral
  rw [Matrix.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [Matrix.mul_smul]
  change v i • (spectral T w * sector T i) = _
  rw [h.spectral_sector _ (Nat.mem_divisors.mp hi).1, smul_smul, mul_comm]

theorem Optimal.invariant_commute (h : Optimal T)
    (m : Invariant (readings T) M) (n : Invariant (readings T) N) : M * N = N * M := by
  obtain ⟨w, rfl⟩ := (h.invariant_iff_spectral _).mp m
  obtain ⟨v, rfl⟩ := (h.invariant_iff_spectral _).mp n
  rw [h.spectral_mul, h.spectral_mul]
  exact congrArg (spectral T) (funext fun i => mul_comm _ _)

theorem spectral_adjoint (T : Table X) (w : ℕ → ℂ) :
    (spectral T w)ᴴ = spectral T (fun i => star (w i)) := by
  rw [spectral, conjTranspose_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [conjTranspose_smul, (sector_hermitian T (Nat.mem_divisors.mp hi).1).eq]

theorem spectral_trace (T : Table X) (w : ℕ → ℂ) :
    (spectral T w).trace = ∑ i ∈ (Fintype.card X).divisors, w i * i.totient := by
  rw [spectral, trace_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [trace_smul, sector_trace T (Nat.mem_divisors.mp hi).1, smul_eq_mul]

theorem Optimal.spectral_one (h : Optimal T) [DecidableEq X] :
    spectral T (fun _ => 1) = 1 := by
  simpa only [spectral, one_smul] using h.resolution

theorem Optimal.isometry_iff (h : Optimal T) [DecidableEq X] (w : ℕ → ℂ) :
    (spectral T w)ᴴ * spectral T w = 1 ↔
      ∀ i, i ∣ Fintype.card X → star (w i) * w i = 1 := by
  rw [spectral_adjoint, h.spectral_mul]
  conv_lhs => rhs; rw [← h.spectral_one]
  exact h.spectral_injective _ _

#print axioms Optimal.invariant_iff_loss
#print axioms Optimal.invariant_iff_spectral
#print axioms Optimal.spectral_injective
#print axioms Optimal.invariant_commute
#print axioms Optimal.isometry_iff
#print axioms spectral_trace

end GaloisForLFunctions.HTGeometry.UniformObservations
