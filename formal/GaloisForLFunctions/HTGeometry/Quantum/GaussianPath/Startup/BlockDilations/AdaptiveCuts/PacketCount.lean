import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.PricedPartition

/-! # Circuit counts on an arbitrary partition with uniformly weak seams -/

open MeasureTheory Finset Real
namespace GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
noncomputable section
variable {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- One successful pattern supplies a common baseline with weak cut
coefficients. The packet tests on this baseline constrain every other
successful pattern, even though the partition was selected from the draw. -/
theorem weak_partition_count (owner : Fin (n+2)→I) (L r s g : ℕ)
    (hL : ∀ i, (sites owner i).card≤L) {t a w R : ℝ} (ht : 0≤t) (ha : 0≤a)
    (hw : 0≤w) (hR : 0≤R) (e F E : ℝ) {m C : ℝ} (hm : 0 ≤ m) (hC : 0<C) :
    open Classical in
    let A := selectedLabels (sites owner)
    let T := cutLabels owner
    let b := Fintype.card I
    let δ := t^2*a*(84*(T.card:ℝ)*w*R)
    π≤2*(t*a)*m → 2*(e+δ)+(t*a)*C*(sqrt 21+2+2*sqrt (21*(2*(r:ℝ))))<1 →
    b*m+g*(sqrt L*C)+sqrt L/C*E<F/(1+a) →
    ∀ z : PathLabel n→ℝ,
    let Z := affordableDraw n s e t ∩ cutBounds T F E w R
    (univ.filter fun j => expand (T∪A j) (1+a) z∈Z).card*2^(b-2*s/(r+1))≤3^g*4^(b-g) := by
  classical
  intro A T b δ hcross htest hfield
  apply priced_partition_count owner L r s g hL ht ha (cutBounds T F E w R)
    e F E (84*(T.card:ℝ)*w*R) hm hC _ hcross htest hfield
  intro j v hj
  have hb := cutBounds_precursor _ _ (le_add_of_nonneg_right ha) F E w R v hj
  refine ⟨hb.1.1.1.1,hb.1.1.1.2,fun y => ?_⟩
  exact boundary_from_weak_cuts _ T (WithLp.toLp 2 v)
    (fun _ hq _ hl h => outside_bond owner y hq hl h) hw hR hb.1.2 (fun l _ => hb.2 l)

#print axioms weak_partition_count
end
end GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
