import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.BorelLift

/-!
# One coupling for a measurable chain of coarsenings

At each stage the mass already coupled projects to the same measure from
either side. Remove it before matching the residual inputs. The sum of
the successive increments dominates every finite partial plan. Therefore
all agreement maxima survive the passage to a countable chain.
-/

open scoped Classical ENNReal
open Filter Topology MeasureTheory Set
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel

open Atomic

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ ν : Measure X} {γ : Measure (X × X)} {f : X → Y}

theorem cancel_right {a b c : Measure X} [IsFiniteMeasure c] (h : a + c ≤ b + c) : a ≤ b := by
  apply Measure.le_iff'.mpr
  intro s
  exact (ENNReal.add_le_add_iff_right (measure_ne_top c s)).mp (Measure.le_iff'.mp h s)

theorem common_add (a b c : Measure X) [IsFiniteMeasure c] :
    a ⊓ b + c = (a + c) ⊓ (b + c) := by
  apply le_antisymm (le_inf (add_le_add_left inf_le_left _) (add_le_add_left inf_le_right _))
  let d := (a + c) ⊓ (b + c)
  have p : c ≤ d := le_inf (Measure.le_add_left le_rfl) (Measure.le_add_left le_rfl)
  have e := Measure.sub_add_cancel_of_le p
  have q : d - c ≤ a ⊓ b := by
    apply le_inf
    · exact cancel_right (c := c) (e.trans_le inf_le_left)
    exact cancel_right (c := c) (e.trans_le inf_le_right)
  exact e.symm.trans_le (add_le_add_left q _)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Complete a subcoupling of equal-mass inputs with an independent
coupling of the residuals. -/
private theorem residual_coupling (e : μ univ = ν univ) :
    ∃ δ : Measure (X × X), δ.fst = μ ∧ δ.snd = ν := by
  by_cases h : μ univ = 0
  · have a := Measure.measure_univ_eq_zero.mp h
    have b := Measure.measure_univ_eq_zero.mp (e.symm.trans h)
    exact ⟨0, Measure.fst_zero.trans a.symm, Measure.snd_zero.trans b.symm⟩
  refine ⟨(μ univ)⁻¹ • μ.prod ν, ?_, ?_⟩
  · apply Measure.ext
    intro s hs
    rw [Measure.fst_apply hs, Measure.smul_apply, smul_eq_mul, ← prod_univ,
      Measure.prod_prod, ← e, mul_comm (μ s), ENNReal.inv_mul_cancel_left h (measure_ne_top _ _)]
  apply Measure.ext
  intro s hs
  rw [Measure.snd_apply hs, Measure.smul_apply, smul_eq_mul, ← univ_prod,
    Measure.prod_prod, ENNReal.inv_mul_cancel_left h (measure_ne_top _ _)]

theorem Subplan.extend (p : Subplan μ ν γ) (e : μ univ = ν univ) :
    ∃ η : Measure (X × X), γ ≤ η ∧ η.fst = μ ∧ η.snd = ν := by
  letI := p.finite
  have q : (μ - γ.fst) univ = (ν - γ.snd) univ := by
    rw [Measure.sub_apply MeasurableSet.univ p.1, Measure.sub_apply MeasurableSet.univ p.2,
      Measure.fst_univ, Measure.snd_univ, e]
  obtain ⟨δ, a, b⟩ := residual_coupling q
  refine ⟨δ + γ, Measure.le_add_left le_rfl, ?_, ?_⟩
  · rw [Measure.fst_add, a, Measure.sub_add_cancel_of_le p.1]
  rw [Measure.snd_add, b, Measure.sub_add_cancel_of_le p.2]

variable [StandardBorelSpace X] [Nonempty X] [MeasurableEq Y]

/-- Additional mass that can be matched without disturbing the old plan. -/
def increment (f : X → Y) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (γ : Measure (X × X)) : Measure (X × X) := lift f (μ - γ.fst) (ν - γ.snd)

omit [MeasurableEq Y] in
theorem step_plan (p : Subplan μ ν γ) (h : Measurable f) :
    Subplan μ ν (γ + increment f μ ν γ) := by
  letI := p.finite
  have q : Subplan (μ - γ.fst) (ν - γ.snd) (increment f μ ν γ) := lift_plan h _ _
  rw [add_comm, Subplan, Measure.fst_add, Measure.snd_add]
  exact ⟨(add_le_add_left q.1 _).trans_eq (Measure.sub_add_cancel_of_le p.1),
    (add_le_add_left q.2 _).trans_eq (Measure.sub_add_cancel_of_le p.2)⟩

theorem step_support (h : Measurable f) (p : ∀ᵐ z ∂γ, z ∈ agreementSet f)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∀ᵐ z ∂γ + increment f μ ν γ, z ∈ agreementSet f :=
  ae_add_measure_iff.mpr ⟨p, lift_support h _ _⟩

theorem step_full (p : Subplan μ ν γ) (h : Measurable f) (a : ∀ᵐ z ∂γ, z ∈ agreementSet f) :
    (γ + increment f μ ν γ).fst.map f = μ.map f ⊓ ν.map f := by
  letI := p.finite
  have l : (μ - γ.fst).map f + γ.fst.map f = μ.map f := by
    rw [← Measure.map_add _ _ h, Measure.sub_add_cancel_of_le p.1]
  have r : (ν - γ.snd).map f + γ.fst.map f = ν.map f := by
    rw [projected_equal h a, ← Measure.map_add _ _ h, Measure.sub_add_cancel_of_le p.2]
  rw [add_comm, Measure.fst_add, Measure.map_add _ _ h, increment, lift_full h, common_add, l, r]

variable {F : ℕ → X → Y}

/-- The plan after the first `n` stages, starting from zero. -/
def initial (F : ℕ → X → Y) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ℕ → Measure (X × X)
  | 0 => 0
  | n + 1 => initial F μ ν n + increment (F n) μ ν (initial F μ ν n)

/-- The countable sum of matched strata. -/
def joint (F : ℕ → X → Y) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Measure (X × X) := Measure.sum fun n => increment (F n) μ ν (initial F μ ν n)

omit [MeasurableEq Y] in
theorem initial_plan (m : ∀ n, Measurable (F n)) (n : ℕ) :
    Subplan μ ν (initial F μ ν n) := by
  induction n with
  | zero => rw [initial, Subplan, Measure.fst_zero, Measure.snd_zero]; exact ⟨bot_le, bot_le⟩
  | succ n ih => rw [initial]; exact step_plan ih (m n)

theorem before (h : Coarsening F) (m : ∀ n, Measurable (F n)) (n : ℕ) :
    ∀ᵐ z ∂initial F μ ν n, z ∈ agreementSet (F n) := by
  induction n with
  | zero => simp [initial, ae_zero]
  | succ n ih =>
    rw [initial]
    exact (step_support (m n) ih μ ν).mono fun _ e =>
      agreementSet_mono (h n _ (Nat.le_succ n)) e

theorem initial_mass (h : Coarsening F) (m : ∀ n, Measurable (F n)) (n : ℕ) :
    initial F μ ν (n+1) univ = capacity (F n) μ ν := by
  have q := step_full (initial_plan (μ := μ) (ν := ν) m n) (m n) (before h m n)
  rw [initial, capacity, ← q, Measure.map_apply (m n) MeasurableSet.univ,
    preimage_univ, Measure.fst_univ]

omit [MeasurableEq Y] in
theorem joint_apply (F : ℕ → X → Y) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : Set (X × X)) : joint F μ ν s = ⨆ n, initial F μ ν n s := by
  rw [joint, Measure.sum_apply_of_countable, ENNReal.tsum_eq_iSup_nat]
  apply iSup_congr
  intro n
  induction n with
  | zero => simp [initial]
  | succ n ih => rw [Finset.sum_range_succ, ih, initial, Measure.add_apply]

omit [MeasurableEq Y] in
theorem initial_le (F : ℕ → X → Y) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (n : ℕ) : initial F μ ν n ≤ joint F μ ν :=
  Measure.le_iff'.mpr fun s => (le_iSup (fun i => initial F μ ν i s) n).trans_eq
    (joint_apply F μ ν s).symm

omit [MeasurableEq Y] in
theorem joint_plan (m : ∀ n, Measurable (F n)) : Subplan μ ν (joint F μ ν) := by
  constructor
  · apply Measure.le_iff.mpr
    intro s hs
    rw [Measure.fst_apply hs, joint_apply]
    exact iSup_le fun n => (Measure.fst_apply hs).symm.trans_le
      (Measure.le_iff'.mp (initial_plan (μ := μ) (ν := ν) m n).1 s)
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.snd_apply hs, joint_apply]
  exact iSup_le fun n => (Measure.snd_apply hs).symm.trans_le
    (Measure.le_iff'.mp (initial_plan (μ := μ) (ν := ν) m n).2 s)

theorem joint_support (m : ∀ n, Measurable (F n)) :
    ∀ᵐ z ∂joint F μ ν, z ∈ ⋃ n, agreementSet (F n) := by
  rw [ae_iff, joint, Measure.sum_apply_of_countable]
  have p (n : ℕ) : increment (F n) μ ν (initial F μ ν n)
      {z | z ∉ ⋃ n, agreementSet (F n)} = 0 :=
    ae_iff.mp ((lift_support (m n) (μ - (initial F μ ν n).fst)
      (ν - (initial F μ ν n).snd)).mono fun _ e => mem_iUnion.mpr ⟨n, e⟩)
  simp only [p, tsum_zero]

theorem joint_agrees (h : Coarsening F) (m : ∀ n, Measurable (F n)) (n : ℕ) :
    joint F μ ν (agreementSet (F n)) = capacity (F n) μ ν := by
  apply le_antisymm ((joint_plan m).agreement (m n))
  apply le_trans _ (Measure.le_iff'.mp (initial_le F μ ν (n+1)) _)
  have p : ∀ᵐ z ∂initial F μ ν (n+1), z ∈ agreementSet (F n) := by
    rw [initial]
    exact step_support (m n) (before h m n) μ ν
  rw [full_measure p, initial_mass h m]

/-- One genuine coupling simultaneously maximizes all countably many
agreement probabilities, with arbitrary finite equal-mass Borel inputs. -/
theorem simultaneous (h : Coarsening F) (m : ∀ n, Measurable (F n)) (e : μ univ = ν univ) :
    ∃ γ : Measure (X × X), γ.fst = μ ∧ γ.snd = ν ∧
      ∀ n, γ (agreementSet (F n)) = capacity (F n) μ ν := by
  obtain ⟨γ, p, a, b⟩ := (joint_plan m).extend e
  refine ⟨γ, a, b, fun n => le_antisymm (Subplan.agreement ⟨a.le, b.le⟩ (m n)) ?_⟩
  exact (joint_agrees h m n).symm.trans_le (Measure.le_iff'.mp p _)

#print axioms step_full
#print axioms joint_plan
#print axioms joint_support
#print axioms joint_agrees
#print axioms simultaneous

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel
