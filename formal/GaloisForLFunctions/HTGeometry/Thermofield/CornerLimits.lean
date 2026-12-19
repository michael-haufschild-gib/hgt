import GaloisForLFunctions.HTGeometry.Thermofield.CollectiveSpectra

/-!
# Labelled limiting observations on all copies with hidden interior spectra

Fix one ground level. Use all corner spectra with excited energies zero
or L, and a labelled family whose excited energies are strictly between
zero and L. Interior labels may move arbitrarily. On all tensor powers
the directed orders, normalized products and labelled limiting readings
remain unchanged. Each tensor experiment is a linear functional. An
interior spectrum is maximal only if the functional vanishes on the
whole box.
-/

namespace GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit
noncomputable section

variable {ι σ : Type*}

/-- One ground state and a list of other levels. -/
def ground (e : ι → ℕ) : Option ι → ℕ
  | none => 0
  | some i => e i

namespace Box

abbrev Labels (ι σ : Type*) := (ι → Bool) ⊕ σ

/-- The table p specifies the distances below the upper face. -/
def energies (L : ℕ) (p : σ → ι → ℕ) : Labels ι σ → ι → ℕ
  | .inl a => fun i => if a i then L else 0
  | .inr s => fun i => L - p s i

def spectra (L : ℕ) (p : σ → ι → ℕ) (a : Labels ι σ) := ground (energies L p a)

def Interior (L : ℕ) (p : σ → ι → ℕ) := ∀ s i, 0 < p s i ∧ p s i < L

theorem le_height (L : ℕ) (p : σ → ι → ℕ) (a : Labels ι σ) (i : ι) :
    energies L p a i ≤ L := by
  cases a with
  | inl a => simp only [energies]; split <;> omega
  | inr s => exact Nat.sub_le _ _

variable [Fintype ι] [DecidableEq ι] [Fintype σ]

theorem column_distance (L : ℕ) (p : σ → ι → ℕ) (i : ι) :
    distance (spectra L p) (some i) none = L := by
  apply le_antisymm
  · refine Finset.sup_le fun a _ => ?_
    simpa only [spectra,ground,Nat.sub_zero] using le_height L p a i
  · have h := (presents_distance (spectra L p) (some i) none).1 (.inl (fun _ => true))
    simpa only [spectra,ground,energies,if_true,add_zero] using h

variable {L : ℕ} {p q : σ → ι → ℕ} {n : ℕ} (u v : Fin n → Option ι)

omit [Fintype ι] in
/-- Signed multiplicity of a level in the two words. -/
def coefficient (i : ι) := gap u v (Pi.single (some i) 1)

omit [Fintype σ] in
private theorem expansion (x : Option ι → ℝ) (h : x none = 0) :
    gap u v x = ∑ i, coefficient u v i * x (some i) := by
  conv => lhs; rw [← Finset.univ_sum_single x,map_sum]
  rw [Fintype.sum_option,h,Pi.single_zero,map_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [show Pi.single (some i) (x (some i)) =
      x (some i) • (Pi.single (some i) (1 : ℝ)) from
        by rw [← Pi.single_smul', smul_eq_mul,mul_one],map_smul,smul_eq_mul,mul_comm]
  rfl

omit [Fintype ι] in
/-- Set a level to the upper endpoint when its coefficient is positive. -/
def corner (i : ι) := decide (0 < coefficient u v i)

omit [Fintype σ] in
private theorem score (L : ℕ) (p : σ → ι → ℕ) (a : Labels ι σ) :
    gap u v (centered none (spectra L p) (some a)) =
      ∑ i, coefficient u v i * (energies L p a i : ℝ) := by
  rw [expansion u v _ (by simp [centered])]
  simp only [centered,level,spectra,ground,Nat.cast_zero,sub_zero]

omit [Fintype ι] [Fintype σ] in
private theorem upper (L : ℕ) (p : σ → ι → ℕ) (i : ι) (a : Labels ι σ) :
    coefficient u v i * (energies L p a i : ℝ) ≤
      coefficient u v i * (energies L p (.inl (corner u v)) i : ℝ) := by
  by_cases h : 0 < coefficient u v i
  · simp only [energies,corner,decide_eq_true_eq,h,if_true]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_height L p a i)) h.le
  · simp only [energies,corner,decide_eq_true_eq,h,if_false,Nat.cast_zero,mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (Nat.cast_nonneg _)

/-- The corner selected by the signs attains the largest order. -/
theorem maximum (L : ℕ) (p : σ → ι → ℕ) :
    (collective (spectra L p) u v : ℝ) =
      ∑ i, coefficient u v i * (energies L p (.inl (corner u v)) i : ℝ) := by
  apply le_antisymm
  · obtain ⟨a,ha⟩ := gap_attained none (spectra L p) u v
    rw [← ha]
    cases a with
    | some a =>
      rw [score]
      exact Finset.sum_le_sum fun i _ => upper u v L p i a
    | none =>
      rw [gap_level]
      simp only [level,Nat.cast_zero,sub_zero]
      apply Finset.sum_nonneg
      intro i _
      simpa [energies] using upper u v L p i (.inl (fun _ => false))
  · rw [← score]
    exact gap_bound none _ u v _

omit [Fintype ι] [Fintype σ] in
private theorem strict (hp : Interior L p) (s : σ) (i : ι)
    (hi : coefficient u v i ≠ 0) :
    coefficient u v i * (energies L p (.inr s) i : ℝ) <
      coefficient u v i * (energies L p (.inl (corner u v)) i : ℝ) := by
  obtain ⟨h₁,h₂⟩ := hp s i
  rcases hi.lt_or_gt with h|h
  · simp only [energies,corner,decide_eq_true_eq,not_lt.mpr h.le,if_false,Nat.cast_zero,mul_zero]
    exact mul_neg_of_neg_of_pos h (Nat.cast_pos.mpr (Nat.sub_pos_of_lt h₂))
  · simp only [energies,corner,decide_eq_true_eq,h,if_true]
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (by omega)) h

/-- The positions of all interior labels can be varied simultaneously. -/
theorem same_orders (L : ℕ) (p q : σ → ι → ℕ) :
    collective (spectra L p) u v = collective (spectra L q) u v := by
  apply Nat.cast_injective (R := ℝ)
  rw [maximum,maximum]
  rfl

theorem selected (hp : Interior L p) (s : σ) :
    gap u v (centered none (spectra L p) (some (.inr s))) =
      (collective (spectra L p) u v : ℝ) ↔ ∀ i, coefficient u v i = 0 := by
  rw [score,maximum]
  constructor
  · intro he i
    by_contra hi
    exact (Finset.sum_lt_sum (fun j _ => upper u v L p j (.inr s))
      ⟨i,Finset.mem_univ i,strict u v hp s i hi⟩).ne he
  · intro h
    simp only [h,zero_mul]

theorem visibility (hp : Interior L p) (hq : Interior L q) (a : Option (Labels ι σ)) :
    weight (together (spectra L p) n) (distance (together (spectra L p) n)) a u v = 0 ↔
    weight (together (spectra L q) n) (distance (together (spectra L q) n)) a u v = 0 := by
  rw [visible_face none,visible_face none]
  rcases a with _|a
  · rw [same_orders u v L p q]
    rfl
  rcases a with a|s
  · rw [same_orders u v L p q]
    rfl
  · rw [selected u v hp,selected u v hq]

/-- Agreement includes the entire labelled zero-temperature chart. -/
theorem all_copies (hp : Interior L p) (hq : Interior L q) (n : ℕ) :
    let r := together (spectra L p) n
    let s := together (spectra L q) n
    distance r = distance s ∧ compose (distance r) = compose (distance s) ∧
      chart r (distance r) 0 = chart s (distance s) 0 := by
  intro r s
  have he : distance r = distance s :=
    funext fun u => funext fun v => same_orders u v L p q
  refine ⟨he,congrArg compose he,?_⟩
  funext X a
  apply Matrix.ext
  intro u v
  have h : weight r (distance r) a u v = 0 ↔ weight s (distance s) a u v = 0 :=
    visibility u v hp hq a
  by_cases hw : weight r (distance r) a u v = 0
  · simp only [chart,hw,h.mp hw]
  · simp only [chart, Complex.ofReal_zero,zero_pow hw,zero_pow (mt h.mpr hw)]

end Box
end
end GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit
