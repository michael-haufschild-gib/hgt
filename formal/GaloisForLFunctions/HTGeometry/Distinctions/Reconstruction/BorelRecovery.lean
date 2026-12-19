import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.BorelLikelihood
import GaloisForLFunctions.HTGeometry.HellingerAffinityFactorization

/-!
# Recovering a binary experiment

One Markov kernel recovers both source laws iff the aggregate gains no
overlap at any positive rational prior. The conditional law under the sum
is a canonical choice. The same surviving unary tests that control the
terminal overlap formula also decide preservation of this recovery
property under directed limits.
-/

open scoped Classical ENNReal NNReal ProbabilityTheory
open Filter Topology MeasureTheory ProbabilityTheory Set
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel

open MarkedMeasure (omega)
open Atomic (Refines Coarsening Realized)

variable {X Y Z J : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ ν ρ : Measure X} {f : X → Y} {g : X → Z} {F : J → X → Y}

/-- A single randomized decoder works on the two observed laws. -/
def Decodable (f : X → Y) (μ ν : Measure X) : Prop :=
  ∃ K : Kernel Y X, IsMarkovKernel K ∧ K ∘ₘ (μ.map f) = μ ∧ K ∘ₘ (ν.map f) = ν

theorem Decodable.swap (a : Decodable f μ ν) : Decodable f ν μ := by
  obtain ⟨K, c, b, d⟩ := a
  exact ⟨K, c, d, b⟩

theorem decode_scale {K : Kernel Y X} (a : K ∘ₘ (μ.map f) = μ) (t : ℝ≥0) :
    K ∘ₘ ((t • μ).map f) = t • μ := by
  rw [ENNReal.smul_def, Measure.map_smul, Measure.comp_smul, a]

theorem Decodable.scale (a : Decodable f μ ν) (s t : ℝ≥0) :
    Decodable f (s • μ) (t • ν) := by
  obtain ⟨K, c, b, d⟩ := a
  exact ⟨K, c, decode_scale b s, decode_scale d t⟩

theorem decode_mix {K : Kernel Y X} (h : Measurable f)
    (a : K ∘ₘ (μ.map f) = μ) (b : K ∘ₘ (ν.map f) = ν) (s t : ℝ≥0) :
    K ∘ₘ ((s • μ + t • ν).map f) = s • μ + t • ν := by
  rw [Measure.map_add _ _ h, Measure.comp_add, decode_scale a, decode_scale b]

theorem Decodable.mix (a : Decodable f μ ν) (h : Measurable f) (r s t u : ℝ≥0) :
    Decodable f (r • μ + s • ν) (t • μ + u • ν) := by
  obtain ⟨K, c, b, d⟩ := a
  exact ⟨K, c, decode_mix h b d r s, decode_mix h b d t u⟩

private theorem kernel_mono {α β : Measure Y} (K : Kernel Y X) (e : α ≤ β) :
    K ∘ₘ α ≤ K ∘ₘ β := by
  apply Measure.le_iff.mpr
  intro s b
  rw [Measure.bind_apply b K.aemeasurable, Measure.bind_apply b K.aemeasurable]
  exact lintegral_mono' e le_rfl

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]

omit [IsFiniteMeasure ν] in
theorem Decodable.zero (a : Decodable f μ ν) (h : Measurable f) : omega f μ ν univ = 0 := by
  obtain ⟨K, c, l, r⟩ := a
  letI := c
  have b : K ∘ₘ (μ.map f ⊓ ν.map f) ≤ μ ⊓ ν :=
    le_inf ((kernel_mono K inf_le_left).trans_eq l) ((kernel_mono K inf_le_right).trans_eq r)
  have e := Measure.le_iff'.mp b univ
  rw [Measure.comp_apply_univ] at e
  rw [MarkedMeasure.omega_apply h _ _ MeasurableSet.univ, Measure.map_apply h MeasurableSet.univ,
    preimage_univ, tsub_eq_zero_iff_le]
  exact e

omit [IsFiniteMeasure ν] in
theorem Decodable.priors (a : Decodable f μ ν) (h : Measurable f) : AllPriors f μ ν :=
  fun _ _ _ => (a.scale _ _).zero h

omit [IsFiniteMeasure ν] in
theorem decode_difference {K : Kernel Y X} (h : Measurable f)
    (a : K ∘ₘ (μ.map f) = μ) (b : K ∘ₘ ((μ + ν).map f) = μ + ν) : K ∘ₘ (ν.map f) = ν := by
  rw [Measure.map_add _ _ h, Measure.comp_add, a, add_comm μ, add_comm μ] at b
  exact le_antisymm (cancel_right b.le) (cancel_right b.ge)

omit [IsFiniteMeasure ν] in
theorem decode_sum_iff (h : Measurable f) : Decodable f μ (μ + ν) ↔ Decodable f μ ν := by
  constructor
  · rintro ⟨K, c, b, d⟩
    exact ⟨K, c, b, decode_difference h b d⟩
  rintro ⟨K, c, b, d⟩
  exact ⟨K, c, b, by rw [Measure.map_add _ _ h, Measure.comp_add, b, d]⟩

variable [StandardBorelSpace X] [Nonempty X]

/-- Sampling conditionally under a reference law recovers every input
whose density is a function of the observed answer. -/
theorem recover_density (h : Measurable f) {d : Y → ℝ≥0∞} (m : Measurable d)
    (e : μ = ρ.withDensity (d ∘ f)) : condDistrib id f ρ ∘ₘ (μ.map f) = μ := by
  have a : μ.map f ⊗ₘ condDistrib id f ρ = μ.map (fun x => (f x, id x)) := by
    rw [e, map_withDensity_comp ρ h m, ← compProd_withDensity_fst _ _ m,
      compProd_map_condDistrib measurable_id.aemeasurable]
    exact (map_withDensity_comp ρ (h.prodMk measurable_id) (m.comp measurable_fst)).symm
  rw [← Measure.snd_compProd, a, Measure.snd,
    Measure.map_map measurable_snd (h.prodMk measurable_id)]
  exact Measure.map_id

/-- Conditional sampling under the sum recovers both source laws. -/
theorem AllPriors.canonical (a : AllPriors f μ ν) (h : Measurable f) :
    condDistrib id f (μ + ν) ∘ₘ (μ.map f) = μ ∧
      condDistrib id f (μ + ν) ∘ₘ (ν.map f) = ν := by
  have e := recover_density h (Measure.measurable_rnDeriv _ _) (likelihood h a)
  exact ⟨e, decode_difference h e
    ((condDistrib_comp_map h.aemeasurable measurable_id.aemeasurable).trans Measure.map_id)⟩

theorem decoder_iff (h : Measurable f) : Decodable f μ ν ↔ AllPriors f μ ν :=
  ⟨fun a => a.priors h, fun a => ⟨condDistrib id f (μ + ν), inferInstance, a.canonical h⟩⟩

theorem decode_separated (h : Measurable f) (z : capacity f μ ν = 0) : Decodable f μ ν := by
  obtain ⟨C, m, s⟩ := (zero_iff h).mp z
  apply (decoder_iff h).mpr
  intro q _ _
  have u : (1 - weight q) • μ ≪ μ := Measure.AbsolutelyContinuous.rfl.smul_left _
  have v : weight q • ν ≪ ν := Measure.AbsolutelyContinuous.rfl.smul_left _
  have e : capacity f ((1 - weight q) • μ) (weight q • ν) = 0 :=
    (zero_iff h).mpr ⟨C, m, s.1.filter_mono u.ae_le, s.2.filter_mono v.ae_le⟩
  rw [MarkedMeasure.omega_apply h _ _ MeasurableSet.univ, tsub_eq_zero_iff_le]
  exact e.trans_le bot_le

variable [MeasurableEq Y]

theorem Decodable.finer (a : Decodable g μ ν) (h : Measurable f)
    (q : Measurable g) (p : Refines f g) : Decodable f μ ν := by
  apply (decoder_iff h).mpr
  intro t l u
  have b := (zero_defect_iff q).mp (a.priors q t l u)
  rw [MarkedMeasure.omega_apply h _ _ MeasurableSet.univ, Measure.map_apply h MeasurableSet.univ,
    preimage_univ, tsub_eq_zero_iff_le]
  exact (capacity_mono h q p _ _).trans_eq b

variable [Preorder J] [IsDirectedOrder J] [Nonempty J]

theorem CompleteAt.decoder (b : CompleteAt ρ F g) (h : Coarsening F)
    (m : ∀ i, Measurable (F i)) (q : Measurable g) (p : ∀ i, Refines (F i) g)
    (u : μ ≪ ρ) (v : ν ≪ ρ) (a : ∀ i, Decodable (F i) μ ν) : Decodable g μ ν := by
  apply (decoder_iff q).mpr
  intro t l r
  have e := (gap_iff h m q p).mp ((reference_iff h m q p ρ).mpr b
    ((1 - weight t) • μ) (weight t • ν) (u.smul_left _) (v.smul_left _))
  apply (zero_defect_iff q).mpr
  apply tendsto_nhds_unique e
  exact tendsto_const_nhds.congr fun i => ((zero_defect_iff (m i)).mp
    ((a i).priors (m i) t l r)).symm

/-- The terminal observer retains every stagewise decodable pair in a
given measure class exactly when it retains all surviving unary questions. -/
theorem reference_decoder_iff (h : Coarsening F) (m : ∀ i, Measurable (F i))
    (q : Measurable g) (p : ∀ i, Refines (F i) g) (ρ : Measure X) [IsFiniteMeasure ρ] :
    (∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν], μ ≪ ρ → ν ≪ ρ →
      ((∀ i, Decodable (F i) μ ν) ↔ Decodable g μ ν)) ↔ CompleteAt ρ F g := by
  constructor
  · intro a B b
    have k (i : J) := (readable_iff (m i) b.1).mp (b.2 i)
    have t (i : J) := decode_separated (m i) (k i)
    have d := (a (ρ.restrict Bᶜ) (ρ.restrict B)
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)).mp t
    let i := Classical.arbitrary J
    rw [readable_iff q b.1, (zero_defect_iff q).mp (d.zero q),
      ← (zero_defect_iff (m i)).mp ((t i).zero (m i))]
    exact k i
  exact fun b _ _ _ _ u v => ⟨b.decoder h m q p u v,
    fun a i => a.finer (m i) q (p i)⟩

/-- For countably cofinal towers the exact condition for all finite laws is
that every pair merged by the terminal observer was merged at some stage. -/
theorem countable_decoder_iff [MeasurableEq Z] [(atTop : Filter J).IsCountablyGenerated]
    (h : Coarsening F) (m : ∀ i, Measurable (F i)) (q : Measurable g)
    (p : ∀ i, Refines (F i) g) :
    (∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ((∀ i, Decodable (F i) μ ν) ↔ Decodable g μ ν)) ↔ Realized F g := by
  rw [← countable_iff h m q p, all_laws_iff h m q p]
  constructor
  · exact fun a ρ _ => (reference_decoder_iff h m q p ρ).mp fun μ ν _ _ _ _ => a μ ν
  intro a μ ν _ _
  exact (reference_decoder_iff h m q p (μ + ν)).mpr (a _) μ ν
    (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
    (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))

#print axioms Decodable.mix
#print axioms AllPriors.canonical
#print axioms decoder_iff
#print axioms reference_decoder_iff
#print axioms countable_decoder_iff

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel
