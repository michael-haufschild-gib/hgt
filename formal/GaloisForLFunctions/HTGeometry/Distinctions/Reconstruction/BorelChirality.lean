import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.BorelRecovery
import GaloisForLFunctions.HTGeometry.GaussianFormationRateRegion

/-!
# One finite information test and an observer reversal

For arbitrary finite laws P and Q, equality of relative entropy between
P and P+Q is a complete recovery test. The ordinary comparison between P
and Q has a precise extra case at infinity. If an involution exchanges
the observed endpoints while their source chirality is nonzero, a
strictly positive rational prior witnesses overlap gain.
-/

open scoped Classical ENNReal NNReal ProbabilityTheory
open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel

open MarkedMeasure (omega)
open Atomic (Refines Coarsening Realized)

variable {X Y Z J : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ ν : Measure X} {f : X → Y} {g : X → Z} {F : J → X → Y}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The comparison with the sum always has a finite value. -/
theorem dominated_bound (e : μ ≤ ν) : klDiv μ ν ≤ ν univ := by
  rw [klDiv_eq_lintegral_klFun_of_ac (Measure.absolutelyContinuous_of_le e), ← lintegral_one]
  apply lintegral_mono_ae
  filter_upwards [Measure.rnDeriv_le_one_of_le e] with x p
  have k : (μ.rnDeriv ν x).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top p
  have n : 0 ≤ (μ.rnDeriv ν x).toReal := ENNReal.toReal_nonneg
  have b := mul_nonpos_of_nonneg_of_nonpos n (Real.log_nonpos n k)
  apply ENNReal.ofReal_le_one.mpr
  rw [klFun]
  linarith only [b, n]

private theorem joint_snd (h : Measurable f) (μ : Measure X) : (jointLaw μ f).snd = μ := by
  have p : Measurable (fun x => (f x, x)) := h.prodMk measurable_id
  rw [jointLaw, Measure.snd, Measure.map_map measurable_snd p]
  exact Measure.map_id

variable [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y]

theorem Decodable.kl (a : Decodable f μ ν) (h : Measurable f) :
    klDiv (μ.map f) (ν.map f) = klDiv μ ν := by
  obtain ⟨K, c, l, r⟩ := a
  letI := c
  letI : Nonempty Y := ⟨f (Classical.arbitrary X)⟩
  have e := klDiv_comp_le (μ.map f) (ν.map f) K
  rw [l, r] at e
  exact le_antisymm (klDiv_map_le μ ν h) e

theorem Decodable.sufficient (a : Decodable f μ ν) (h : Measurable f) :
    IsKLPairSufficient μ ν f := ⟨a.kl h, a.swap.kl h⟩

/-- The only extra way to preserve a directed cost is for it to be infinite
already on the observed experiment. -/
theorem kl_iff (h : Measurable f) :
    klDiv (μ.map f) (ν.map f) = klDiv μ ν ↔
      Decodable f μ ν ∨ klDiv (μ.map f) (ν.map f) = ∞ := by
  constructor
  · intro a
    by_cases k : klDiv (μ.map f) (ν.map f) = ∞
    · exact Or.inr k
    have e := (klDiv_map_eq_iff μ ν h k).mp a
    left
    refine ⟨(jointLaw ν f).condKernel, inferInstance, ?_, ?_⟩
    · rw [← jointLaw_fst μ h, ← Measure.snd_compProd, ← e, Measure.disintegrate, joint_snd h]
    rw [← jointLaw_fst ν h, ← Measure.snd_compProd, Measure.disintegrate, joint_snd h]
  rintro (a | e)
  · exact a.kl h
  exact le_antisymm (klDiv_map_le μ ν h) (e.symm ▸ le_top)

/-- The two-direction criterion automatically accepts two infinite output
costs. At every other pair it is equivalent to a common decoder. -/
theorem sufficient_iff (h : Measurable f) :
    IsKLPairSufficient μ ν f ↔ Decodable f μ ν ∨
      (klDiv (μ.map f) (ν.map f) = ∞ ∧ klDiv (ν.map f) (μ.map f) = ∞) := by
  constructor
  · rintro ⟨a, b⟩
    rcases (kl_iff h).mp a with u | u
    · exact Or.inl u
    rcases (kl_iff h).mp b with v | v
    · exact Or.inl v.swap
    exact Or.inr ⟨u, v⟩
  rintro (a | ⟨u, v⟩)
  · exact a.sufficient h
  exact ⟨(kl_iff h).mpr (Or.inr u), (kl_iff h).mpr (Or.inr v)⟩

/-- A single always-finite relative entropy comparison decides exact
recovery of both laws, including mutually singular ones. -/
theorem pooled_iff (h : Measurable f) :
    klDiv (μ.map f) ((μ + ν).map f) = klDiv μ (μ + ν) ↔ Decodable f μ ν := by
  have p : μ.map f ≤ (μ + ν).map f := Measure.map_mono (Measure.le_add_right le_rfl) h
  have k := ((dominated_bound p).trans_lt (measure_lt_top _ _)).ne
  rw [kl_iff h, or_iff_left k, decode_sum_iff h]

theorem pooled_priors (h : Measurable f) :
    klDiv (μ.map f) ((μ + ν).map f) = klDiv μ (μ + ν) ↔ AllPriors f μ ν :=
  (pooled_iff h).trans (decoder_iff h)

/-- A merger with nonzero chirality hidden by a reversible output has a
positive scalar overlap witness at some rational prior. -/
theorem reversal_witness (h : Measurable f) {θ : Y → Y} (m : Measurable θ)
    (i : ∀ y, θ (θ y) = y) (r : (μ.map f).map θ = ν.map f) (c : klChirality μ ν ≠ 0) :
    ∃ q : ℚ, 0 < weight q ∧ weight q < 1 ∧
      0 < omega f ((1 - weight q) • μ) (weight q • ν) univ := by
  by_contra n
  have a : AllPriors f μ ν := by
    intro q l u
    exact le_antisymm (le_of_not_gt (fun b => n ⟨q, l, u, b⟩)) bot_le
  exact c (klChirality_eq_zero_of_sufficient_reversal μ ν h
    (((decoder_iff h).mpr a).sufficient h) m i r
    (map_reversal_reverse_of_involution _ _ m i r))

/-- The original chronology selection conclusion using measured gains
instead of a postulated equality of two relative entropies. -/
theorem selection {I : Type*} [LinearOrder I] (C : StrictKLChronology I X) (s t : I)
    (h : Measurable f) (a : AllPriors f (C.law s) (C.law t)) {θ : Y → Y}
    (m : Measurable θ) (i : ∀ y, θ (θ y) = y)
    (r : ((C.law s).map f).map θ = (C.law t).map f) : s = t := by
  letI := C.finite s
  letI := C.finite t
  exact sufficientReversalSelection C s t (Y := Y)
    ⟨f, h, ((decoder_iff h).mpr a).sufficient h, θ, m, i, r,
      map_reversal_reverse_of_involution _ _ m i r⟩

omit [StandardBorelSpace Y] in
theorem readable_error {ρ : Measure X} {B : Set X} (h : Measurable f) [MeasurableEq Y]
    (b : MeasurableSet B) (r : Readable ρ f B) (u : μ ≪ ρ) (v : ν ≪ ρ) :
    capacity f μ ν ≤ error μ ν B := by
  let G : ℕ → X → Y := fun _ => f
  have e : Covered G (lift f μ ν) := ⟨id, monotone_id,
    (lift_support h μ ν).mono fun _ a => mem_iUnion.mpr ⟨0, a⟩⟩
  rw [← lift_mass]
  exact weak_duality (lift_plan h μ ν) e u v ⟨b, fun _ => r⟩

variable [Preorder J] [IsDirectedOrder J] [Nonempty J] [StandardBorelSpace Z]

/-- A strictly positive terminal loss has either a stage witness or a
surviving binary test that attains the direct source error yet strictly
improves on every terminal decoder. -/
theorem stage_or_test {ρ : Measure X} [IsFiniteMeasure ρ] (h : Coarsening F)
    (m : ∀ i, Measurable (F i)) (q : Measurable g) (u : μ ≪ ρ) (v : ν ≪ ρ)
    (e : 0 < omega g μ ν univ) :
    (∃ i, 0 < omega (F i) μ ν univ) ∨
      (∀ i, omega (F i) μ ν univ = 0) ∧
        ∃ B, Survives ρ F B ∧ ¬ Readable ρ g B ∧ error μ ν B = (μ ⊓ ν) univ ∧
          error μ ν B < capacity g μ ν := by
  by_cases w : ∃ i, 0 < omega (F i) μ ν univ
  · exact Or.inl w
  have z : ∀ i, omega (F i) μ ν univ = 0 := fun i =>
    le_antisymm (le_of_not_gt (fun b => w ⟨i, b⟩)) bot_le
  obtain ⟨γ, B, _, _, r, a, c⟩ := duality h m u v
  have l : error μ ν B = (μ ⊓ ν) univ := by
    rw [← a, c, iSup_congr (fun i => (zero_defect_iff (m i)).mp (z i)), iSup_const]
  have k : error μ ν B < capacity g μ ν := by
    rw [l]
    have d := Measure.le_iff'.mp (base_le q μ ν) univ
    rw [Measure.map_apply q MeasurableSet.univ, preimage_univ] at d
    exact lt_of_le_of_ne d fun b => (ne_of_gt e) ((zero_defect_iff q).mpr b.symm)
  exact Or.inr ⟨z, B, r, fun t => (not_lt_of_ge (readable_error q r.1 t u v)) k, l, k⟩

/-- A countably cofinal tower needs no additional measurable saturation
condition if every terminal equality occurs at a stage. -/
theorem stage_witness [(atTop : Filter J).IsCountablyGenerated] (h : Coarsening F)
    (m : ∀ i, Measurable (F i)) (q : Measurable g)
    (p : ∀ i, Refines (F i) g) (a : Realized F g) {θ : Z → Z} (b : Measurable θ)
    (k : ∀ z, θ (θ z) = z) (r : (μ.map g).map θ = ν.map g) (c : klChirality μ ν ≠ 0) :
    ∃ i t, 0 < weight t ∧ weight t < 1 ∧
      0 < omega (F i) ((1 - weight t) • μ) (weight t • ν) univ := by
  obtain ⟨t, l, w, e⟩ := reversal_witness q b k r c
  have d := (all_laws_iff h m q p).mp ((countable_iff h m q p).mpr a) (μ + ν)
  have u : μ ≪ μ + ν := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have v : ν ≪ μ + ν := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  rcases stage_or_test h m q (u.smul_left (1 - weight t)) (v.smul_left (weight t)) e with
    ⟨i, j⟩ | ⟨_, B, s, n, _⟩
  · exact ⟨i, t, l, w, j⟩
  exact (n (d B s)).elim

#print axioms dominated_bound
#print axioms Decodable.sufficient
#print axioms kl_iff
#print axioms sufficient_iff
#print axioms pooled_iff
#print axioms pooled_priors
#print axioms reversal_witness
#print axioms selection
#print axioms stage_or_test
#print axioms stage_witness

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel
