import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Atomic

/-!
# Tight atomic measures and variation

Tightness refers to finite subsets of the specified index space. Under
coordinatewise convergence it detects exactly the mass missing at the
limit. This also gives a varying bound for sums over moving fibres.
-/

open scoped Classical
open Filter Topology
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Atomic

variable {I X Y Z : Type*} {l : Filter I} {U V : I → X → ℝ} {u v : X → ℝ}

def tail (s : Finset X) (u : X → ℝ) : ℝ := (∑' x, u x) - ∑ x ∈ s, u x

/-- Tightness along a filter, allowing an initial segment to be discarded. -/
def Tight (l : Filter I) (U : I → X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s : Finset X, ∀ᶠ i in l, tail s (U i) < ε

def UniformlyTight (U : I → X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s : Finset X, ∀ i, tail s (U i) < ε

def variation (u v : X → ℝ) : ℝ := ∑' x, |u x - v x|

/-- Coordinatewise convergence and tightness of finite positive inputs. -/
def Tends (l : Filter I) (U : I → X → ℝ) (u : X → ℝ) : Prop :=
  (∀ i, Weight (U i)) ∧ Weight u ∧
    (∀ x, Tendsto (fun i => U i x) l (𝓝 (u x))) ∧ Tight l U

theorem finite_tail (hu : Weight u) {ε : ℝ} (h : 0 < ε) : ∃ s : Finset X, tail s u < ε := by
  have a : Tendsto (fun s : Finset X => ∑ x ∈ s, u x) atTop (𝓝 (∑' x, u x)) := hu.2.hasSum
  have t : Tendsto (fun s => tail s u) atTop (𝓝 0) := by
    simpa only [tail, sub_self] using a.const_sub (∑' x, u x)
  exact (t.eventually_lt_const h).exists

theorem tail_mono (hu : Weight u) (hv : Weight v) (h : u ≤ v) (s : Finset X) :
    tail s u ≤ tail s v := by
  have e {w : X → ℝ} (hw : Weight w) :
      tail s w = ∑' x : ↥((↑s : Set X)ᶜ), w x := by
    rw [tail, sub_eq_iff_eq_add, add_comm]
    exact hw.2.sum_add_tsum_compl.symm
  rw [e hu, e hv]
  exact (hu.2.subtype _).tsum_le_tsum (fun x => h x) (hv.2.subtype _)

theorem Tight.mono (h : Tight l U) (hU : ∀ i, Weight (U i)) (hV : ∀ i, Weight (V i))
    (p : ∀ i, V i ≤ U i) : Tight l V := by
  intro ε hε
  obtain ⟨s, hs⟩ := h ε hε
  exact ⟨s, hs.mono fun i a => (tail_mono (hV i) (hU i) (p i) s).trans_lt a⟩

theorem dominated (hu : Weight u) (hV : ∀ i, Weight (V i)) (p : ∀ i, V i ≤ u) :
    UniformlyTight V := by
  intro ε hε
  obtain ⟨s, hs⟩ := finite_tail hu hε
  exact ⟨s, fun i => (tail_mono (hV i) hu (p i) s).trans_lt hs⟩

/-- For a fixed pair, the cumulative defect viewed on any common coarsening
is uniformly tight, independently of the topology used to take limits. -/
theorem projected_tight (hu : Weight u) (hv : Weight v) (g : X → Z) (F : I → X → Y) :
    UniformlyTight (fun i => projected g (F i) u v) :=
  dominated (hu.defect hv g) (fun i => hu.projected hv g (F i))
    (fun i z => (projected_bounds hu hv g (F i) z).2)

theorem UniformlyTight.tight (h : UniformlyTight U) (l : Filter I) : Tight l U := by
  intro ε hε
  obtain ⟨s, hs⟩ := h ε hε
  exact ⟨s, Eventually.of_forall hs⟩

theorem sequence_tight {W : ℕ → X → ℝ} (hW : ∀ i, Weight (W i)) :
    Tight atTop W ↔ UniformlyTight W := by
  refine ⟨fun h ε hε => ?_, fun h => h.tight _⟩
  obtain ⟨s, hs⟩ := h ε hε
  obtain ⟨n, hn⟩ := eventually_atTop.mp hs
  have enlarge (i : ℕ) (a b : Finset X) (e : a ⊆ b) : tail b (W i) ≤ tail a (W i) :=
    sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg e (fun x _ _ => (hW i).1 x)) _
  clear hs
  induction n generalizing s with
  | zero => exact ⟨s, fun i => hn i (Nat.zero_le _)⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := finite_tail (hW n) hε
    have next : ∀ i ≥ n, tail (s ∪ t) (W i) < ε := by
      intro i hi
      rcases hi.eq_or_lt with rfl | c
      · exact (enlarge _ t _ Finset.subset_union_right).trans_lt ht
      exact (enlarge _ s _ Finset.subset_union_left).trans_lt (hn i c)
    exact ih _ next

/-- For pointwise limits, tightness is precisely conservation of mass
through the limiting operation. -/
theorem tight_iff (hU : ∀ i, Weight (U i)) (hu : Weight u)
    (p : ∀ x, Tendsto (fun i => U i x) l (𝓝 (u x))) :
    Tight l U ↔ Tendsto (fun i => ∑' x, U i x) l (𝓝 (∑' x, u x)) := by
  have fin (s : Finset X) : Tendsto (fun i => ∑ x ∈ s, U i x) l (𝓝 (∑ x ∈ s, u x)) :=
    tendsto_finsetSum s fun x _ => p x
  constructor
  · intro tight
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have q : Tendsto (fun s : Finset X => ∑ x ∈ s, u x) atTop (𝓝 (∑' x, u x)) :=
        hu.2.hasSum
      obtain ⟨s, hs⟩ := (q.eventually_const_lt ha).exists
      exact ((fin s).eventually_const_lt hs).mono fun i hi =>
        hi.trans_le ((hU i).2.sum_le_tsum s fun x _ => (hU i).1 x)
    intro b hb
    obtain ⟨s, hs⟩ := tight ((b - ∑' x, u x) / 2) (by linarith only [hb])
    have hfin : (∑ x ∈ s, u x) ≤ ∑' x, u x := hu.2.sum_le_tsum s fun x _ => hu.1 x
    have less : (∑ x ∈ s, u x) < b - (b - ∑' x, u x) / 2 := by linarith only [hb, hfin]
    filter_upwards [hs, (fin s).eventually_lt_const less] with i a c
    unfold tail at a
    linarith only [a, c]
  intro h ε hε
  obtain ⟨s, hs⟩ := finite_tail hu hε
  exact ⟨s, (h.sub (fin s)).eventually_lt_const hs⟩

theorem fixed (hu : Weight u) (l : Filter I) : Tends l (fun _ => u) u :=
  ⟨fun _ => hu, hu, fun _ => tendsto_const_nhds,
    (dominated hu (fun _ => hu) (fun _ => le_rfl)).tight l⟩

theorem Tends.sum (h : Tends l U u) :
    Tendsto (fun i => ∑' x, U i x) l (𝓝 (∑' x, u x)) :=
  (tight_iff h.1 h.2.1 h.2.2.1).mp h.2.2.2

theorem Tends.bounded (h : Tends l U u) (p : ∀ i, Weight (V i)) (q : Weight v)
    (r : ∀ x, Tendsto (fun i => V i x) l (𝓝 (v x))) (a : ∀ i, V i ≤ U i) :
    Tends l V v := ⟨p, q, r, h.2.2.2.mono h.1 p a⟩

theorem Tends.keep (h : Tends l U u) (g : X → Z) (z : Z) :
    Tends l (fun i => keep g z (U i)) (keep g z u) := by
  refine h.bounded (fun i => (h.1 i).keep g z) (h.2.1.keep g z) ?_ ?_
  · intro x
    by_cases e : g x = z
    · simpa only [Atomic.keep, if_pos e] using h.2.2.1 x
    simp only [Atomic.keep, if_neg e]
    exact tendsto_const_nhds
  intro i x
  by_cases e : g x = z <;> simp [Atomic.keep, e, (h.1 i).1 x]

theorem Tends.push (h : Tends l U u) (g : X → Z) :
    Tends l (fun i => push g (U i)) (push g u) := by
  have p := fun i => (h.1 i).push g
  have q := h.2.1.push g
  have r : ∀ z, Tendsto (fun i => Atomic.push g (U i) z) l (𝓝 (Atomic.push g u z)) :=
    fun z => (h.keep g z).sum
  refine ⟨p, q, r, (tight_iff p q r).mpr ?_⟩
  simpa only [(push_sum g h.2.1.2).tsum_eq] using
    (h.sum.congr fun i => (push_sum g (h.1 i).2).tsum_eq.symm)

theorem Tends.minimum (h : Tends l U u) (k : Tends l V v) :
    Tends l (fun i x => min (U i x) (V i x)) (fun x => min (u x) (v x)) :=
  h.bounded (fun i => (h.1 i).minimum (k.1 i)) (h.2.1.minimum k.2.1)
    (fun x => (h.2.2.1 x).min (k.2.2.1 x)) (fun _ _ => min_le_left _ _)

theorem Tends.add (h : Tends l U u) (k : Tends l V v) :
    Tends l (fun i x => U i x + V i x) (fun x => u x + v x) := by
  have a (i : I) : Weight (fun x => U i x + V i x) :=
    ⟨fun x => add_nonneg ((h.1 i).1 x) ((k.1 i).1 x), (h.1 i).2.add (k.1 i).2⟩
  have b : Weight (fun x => u x + v x) :=
    ⟨fun x => add_nonneg (h.2.1.1 x) (k.2.1.1 x), h.2.1.2.add k.2.1.2⟩
  have c := fun x => (h.2.2.1 x).add (k.2.2.1 x)
  refine ⟨a, b, c, (tight_iff a b c).mpr ?_⟩
  rw [h.2.1.2.tsum_add k.2.1.2]
  exact (h.sum.add k.sum).congr fun i => ((h.1 i).2.tsum_add (k.1 i).2).symm

theorem Tends.variation (h : Tends l U u) :
    Tendsto (fun i => variation (U i) u) l (𝓝 0) := by
  have a (i : I) : Weight (fun x => |U i x - u x|) :=
    ⟨fun _ => abs_nonneg _, ((h.1 i).2.sub h.2.1.2).abs⟩
  have b : Weight (fun _ : X => (0 : ℝ)) := ⟨fun _ => le_rfl, summable_zero⟩
  have c (x : X) : Tendsto (fun i => |U i x - u x|) l (𝓝 0) := by
    simpa only [sub_self, abs_zero] using ((h.2.2.1 x).sub_const (u x)).abs
  have d (i : I) (x : X) : |U i x - u x| ≤ U i x + u x := by
    rw [abs_sub_le_iff]
    constructor <;> linarith only [(h.1 i).1 x, h.2.1.1 x]
  simpa only [Atomic.variation, tsum_zero] using ((h.add (fixed h.2.1 l)).bounded a b c d).sum

theorem variation_coord (hU : ∀ i, Weight (U i)) (hu : Weight u)
    (h : Tendsto (fun i => variation (U i) u) l (𝓝 0)) (x : X) :
    Tendsto (fun i => U i x) l (𝓝 (u x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => abs_nonneg _) (fun i => ((hU i).2.sub hu.2).abs.le_tsum x
      (fun _ _ => abs_nonneg _))

theorem variation_iff (hU : ∀ i, Weight (U i)) (hu : Weight u) :
    Tendsto (fun i => variation (U i) u) l (𝓝 0) ↔ Tends l U u := by
  refine ⟨fun h => ?_, fun h => h.variation⟩
  have p := variation_coord hU hu h
  refine ⟨hU, hu, p, (tight_iff hU hu p).mpr ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => abs_nonneg _) (fun i => ?_)
  rw [abs_sub_le_iff]
  constructor
  · rw [← (hU i).2.tsum_sub hu.2]
    exact ((hU i).2.sub hu.2).tsum_le_tsum (fun _ => le_abs_self _) ((hU i).2.sub hu.2).abs
  rw [← hu.2.tsum_sub (hU i).2]
  exact (hu.2.sub (hU i).2).tsum_le_tsum
    (fun x => (le_abs_self _).trans_eq (abs_sub_comm (u x) (U i x))) ((hU i).2.sub hu.2).abs

#print axioms projected_tight
#print axioms sequence_tight
#print axioms tight_iff
#print axioms variation_iff

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Atomic
