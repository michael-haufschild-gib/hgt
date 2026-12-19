import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Tightness

/-!
# Moving fibres

Divide each observed minimum proportionally among the source atoms of
the left profile. These shares have a common bound on the source even
when every output label changes. Pairwise stabilization of equality tests
therefore controls the entire projected defect in variation.
-/

open scoped Classical
open Filter Topology
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Atomic

variable {I X Y Z K : Type*} {l : Filter I} {U V : I → X → ℝ} {u v : X → ℝ}
  {f : X → Y} {g : X → Z} {F : I → X → K}

/-- Amount assigned back to an atom of the first profile. -/
def share (f : X → Y) (u v : X → ℝ) (x : X) : ℝ :=
  u x * (min (push f u (f x)) (push f v (f x)) / push f u (f x))

theorem share_bounds (hu : Weight u) (hv : Weight v) (f : X → Y) (x : X) :
    0 ≤ share f u v x ∧ share f u v x ≤ u x := by
  have a := (hu.push f).1 (f x)
  have b := (hv.push f).1 (f x)
  exact ⟨mul_nonneg (hu.1 x) (div_nonneg (le_min a b) a),
    mul_le_of_le_one_right (hu.1 x) (div_le_one_of_le₀ (min_le_left _ _) a)⟩

theorem Weight.share (hu : Weight u) (hv : Weight v) (f : X → Y) :
    Weight (share f u v) :=
  let h := share_bounds hu hv f
  ⟨fun x => (h x).1, Summable.of_nonneg_of_le (fun x => (h x).1) (fun x => (h x).2) hu.2⟩

theorem push_share (hv : Weight v) (f : X → Y) (u : X → ℝ) (y : Y) :
    push f (share f u v) y = min (push f u y) (push f v y) := by
  have e : push f (share f u v) y =
      push f u y * (min (push f u y) (push f v y) / push f u y) := by
    unfold push
    rw [← tsum_mul_right]
    apply tsum_congr
    intro x
    by_cases p : f x = y <;> simp [keep, share, push, p]
  rw [e]
  by_cases p : push f u y = 0
  · rw [p, zero_mul, min_eq_left ((hv.push f).1 y)]
  exact mul_div_cancel₀ _ p

theorem capacity_share (hu : Weight u) (hv : Weight v) (f : X → Y) :
    capacity f u v = ∑' x, share f u v x := by
  rw [← (push_sum f (hu.share hv f).2).tsum_eq]
  exact tsum_congr fun y => (push_share hv f u y).symm

private theorem local_share (h : Refines f g) (z : Z) (u v : X → ℝ) :
    share f (keep g z u) (keep g z v) = keep g z (share f u v) := by
  funext x
  by_cases e : g x = z
  · have p : above g f z (f x) := ⟨x, rfl, e⟩
    simp only [share, push_keep h, if_pos p, keep, if_pos e]
  simp [share, keep, e]

/-- Changing the common labels preserves the total accumulated defect. -/
theorem sum_projected (hu : Weight u) (hv : Weight v) (h : Refines f g) :
    (∑' z, projected g f u v z) = ∑' y, defect f u v y := by
  have e (z : Z) : capacity f (keep g z u) (keep g z v) = push g (share f u v) z := by
    rw [capacity_share (hu.keep g z) (hv.keep g z), local_share h]
    rfl
  unfold projected
  simp only [e]
  rw [((hu.share hv f).push g).2.tsum_sub ((hu.minimum hv).push g).2,
    (push_sum g (hu.share hv f).2).tsum_eq, (push_sum g (hu.minimum hv).2).tsum_eq,
    total hu hv f, capacity_share hu hv f]

theorem total_mono (hu : Weight u) (hv : Weight v) (h : Refines f g) :
    (∑' y, defect f u v y) ≤ ∑' z, defect g u v z := by
  rw [← sum_projected hu hv h]
  exact (hu.projected hv g f).2.tsum_le_tsum
    (fun z => (projected_bounds hu hv g f z).2) (hu.defect hv g).2

/-- Each fixed pair of source atoms eventually gives the limiting equality bit. -/
def Stabilizes (l : Filter I) (F : I → X → K) (f : X → Y) : Prop :=
  ∀ x y, ∀ᶠ i in l, F i x = F i y ↔ f x = f y

theorem moving_class (h : Stabilizes l F f) (a : Tends l U u) (x : X) :
    Tendsto (fun i => push (F i) (U i) (F i x)) l (𝓝 (push f u (f x))) := by
  have c : Tends l (fun i => keep (F i) (F i x) (U i)) (keep f (f x) u) := by
    refine a.bounded (fun i => (a.1 i).keep (F i) (F i x)) (a.2.1.keep f (f x)) ?_ ?_
    · intro y
      by_cases e : f y = f x
      · rw [keep, if_pos e]
        exact (a.2.2.1 y).congr' ((h y x).mono fun i q => (if_pos (q.mpr e)).symm)
      rw [keep, if_neg e]
      exact tendsto_const_nhds.congr' ((h y x).mono fun i q =>
        (if_neg (fun p => e (q.mp p))).symm)
    intro i y
    by_cases p : F i y = F i x <;> simp [keep, p, (a.1 i).1 y]
  exact c.sum

theorem moving_shares (h : Stabilizes l F f) (a : Tends l U u) (b : Tends l V v) :
    Tends l (fun i => share (F i) (U i) (V i)) (share f u v) := by
  have p := fun i => share_bounds (a.1 i) (b.1 i) (F i)
  refine a.bounded (fun i => (a.1 i).share (b.1 i) (F i)) (a.2.1.share b.2.1 f) ?_
    (fun i x => (p i x).2)
  intro x
  by_cases e : u x = 0
  · have z := share_bounds a.2.1 b.2.1 f x
    rw [le_antisymm (z.2.trans_eq e) z.1]
    have k := a.2.2.1 x
    rw [e] at k
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds k
      (fun i => (p i x).1) (fun i => (p i x).2)
  have q : push f u (f x) ≠ 0 :=
    ne_of_gt ((lt_of_le_of_ne (a.2.1.1 x) (Ne.symm e)).trans_le (a.2.1.le_push f x))
  have left := moving_class h a x
  exact (a.2.2.1 x).mul ((left.min (moving_class h b x)).div left q)

theorem moving_capacity (h : Stabilizes l F f) (a : Tends l U u) (b : Tends l V v) :
    Tendsto (fun i => capacity (F i) (U i) (V i)) l (𝓝 (capacity f u v)) := by
  rw [capacity_share a.2.1 b.2.1 f]
  exact (moving_shares h a b).sum.congr fun i => (capacity_share (a.1 i) (b.1 i) (F i)).symm

theorem moving_total (h : Stabilizes l F f) (a : Tends l U u) (b : Tends l V v) :
    Tendsto (fun i => ∑' y, defect (F i) (U i) (V i) y) l (𝓝 (∑' y, defect f u v y)) := by
  rw [total a.2.1 b.2.1 f]
  exact ((moving_capacity h a b).sub (a.minimum b).sum).congr
    fun i => (total (a.1 i) (b.1 i) (F i)).symm

theorem moving_projected (h : Stabilizes l F f) (a : Tends l U u) (b : Tends l V v)
    (g : X → Z) : Tends l (fun i => projected g (F i) (U i) (V i)) (projected g f u v) := by
  refine (a.push g).bounded (fun i => (a.1 i).projected (b.1 i) g (F i))
    (a.2.1.projected b.2.1 g f) ?_ ?_
  · intro z
    exact (moving_capacity h (a.keep g z) (b.keep g z)).sub
      (((a.minimum b).push g).2.2.1 z)
  intro i z
  apply (projected_bounds (a.1 i) (b.1 i) g (F i) z).2.trans
  exact (sub_le_self _ ((((a.1 i).minimum (b.1 i)).push g).1 z)).trans (min_le_left _ _)

/-- Once equality tests stabilize, the only possible discontinuity is a
terminal identification of classes with opposite signed imbalances. -/
theorem moving_iff [l.NeBot] (h : Stabilizes l F f) (a : Tends l U u) (b : Tends l V v)
    (p : Refines f g) :
    Tendsto (fun i => variation (projected g (F i) (U i) (V i)) (defect g u v)) l (𝓝 0) ↔
      ∀ z, Aligned g f u v z := by
  have t := moving_projected h a b g
  constructor
  · intro e z
    exact (projected_full a.2.1 b.2.1 p z).mp
      (tendsto_nhds_unique (t.2.2.1 z) (variation_coord t.1 (a.2.1.defect b.2.1 g) e z))
  intro w
  have q : projected g f u v = defect g u v :=
    funext fun z => (projected_full a.2.1 b.2.1 p z).mpr (w z)
  rw [← q]
  exact t.variation

#print axioms sum_projected
#print axioms total_mono
#print axioms moving_total
#print axioms moving_projected
#print axioms moving_iff

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Atomic
