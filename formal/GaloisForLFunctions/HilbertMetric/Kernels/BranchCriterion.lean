import GaloisForLFunctions.HilbertMetric.Kernels.BranchBase
import GaloisForLFunctions.HilbertMetric.Kernels.SilentSignals

/-!
# When an additional scalar test leaves every proper record intact

If adjoining at most r equations lengthens each individual string
by r, every deletion has exactly the same dimension as before and
therefore exactly the same image. End-detecting measurements on the
canonical base yield such equations whenever its strings are full.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Deletion
open Memory

variable [Fintype ι] [DecidableEq ι] {L H U : Family ι} {m n r : ℕ} {i : ι}
theorem fixed_projection (h : Depth N L) (u : Depth N U)
    (e : L ≤ U) (i : ι) (hd : loss L ≤ loss U + r)
    (hl : level i L = r + level i U) : outside i L = outside i U := by
  by_contra hn
  have he := loss_strict (onSites_depth h (apart i)) (onSites_depth u (apart i))
    (lt_of_le_of_ne (outside_mono i e) hn)
  have hv := level_size u i
  have hw := level_size h i
  change loss (outside i U) < loss (outside i L) at he
  omega

theorem at_full_length (h : Depth N L) (u : Depth N U)
    (a : AlgebraMetric (metric N L)) (e : L ≤ U) (o : ι)
    (hd : loss L ≤ loss U + r) (hl : ∀ i, level i L = r + level i U) :
    Layer U r L := by
  have s : Same L U := fun i => fixed_projection h u e i hd (hl i)
  have hv := levels h u (s o)
  rw [sup_eq_right.mpr e,hl] at hv
  exact ⟨e,s,Nat.add_right_cancel hv,N,h,a⟩

def Full (o : ι) (r : ℕ) (U : Family ι) :=
  ∀ i, level i (base o r U) = r + level i U

omit [Fintype ι] [DecidableEq ι] in
theorem contains_depth (h : Depth N U) {o : ι} (v : Contains o r U H) :
    Depth (r+N) H := by
  refine ⟨v.1,fun x => ?_⟩
  rw [pow_add,mul_smul]
  exact v.2.2.2 _ (h.2 x)

/-- Extra signals can be included in the base, subject to the same
test on individual strings. -/
theorem silent_relative (h : Depth N U) {o : ι} (v : Contains o r U H) (e : H ≤ U)
    (hf : ∀ i, level i H = r + level i U) {z : Dual ℝ (State H)} (hz : HitsEnds H z) :
    Layer U r (silent U H z) := by
  have k := contains_depth h v
  have hu := h.raise_order (Nat.le_add_left N r)
  have hs := silent_depth k h e z
  have hle := silent_below U H z
  have b := base_interval hs ((smallest v).trans (below_silent k e z)) hle
  exact at_full_length hs hu b hle o (silent_bound k h v.2.2.2 z)
    fun i => (silent_level k h e hz i).trans (hf i)

theorem silent_layer (h : Depth N U) (a : AlgebraMetric (metric N U))
    {o : ι} (hf : Full o r U) {z : Dual ℝ (State (base o r U))}
    (hz : HitsEnds (base o r U) z) :
    Layer U r (silent U (base o r U) z) :=
  silent_relative h (spans o r U) (base_below h a o r) hf hz

/-- A necessary and sufficient test using only the given algebra. -/
theorem layer_iff (h : Depth N U) (a : AlgebraMetric (metric N U))
    (hc : 3 ≤ Fintype.card ι) (o : ι) (r : ℕ) :
    (∃ L, Layer U r L) ↔ Full o r U := by
  refine ⟨fun ⟨_,e⟩ => e.full_strings hc h o,fun hf => ?_⟩
  obtain ⟨z,hz⟩ := choose_sensor (base_depth h o r)
  exact ⟨_,silent_layer h a hf hz⟩

/-- Each isolated last coefficient must survive reduction by the canonical base. -/
theorem marks_iff (h : Depth N U) (a : AlgebraMetric (metric N U))
    (hc : 3 ≤ Fintype.card ι) (o : ι) (r : ℕ) :
    (∃ L, Layer U (r+1) L) ↔ ∀ i, (X:ℝ[X])^(r + level i U) • mark i ∉ base o (r+1) U := by
  rw [layer_iff h a hc o,Full]
  apply forall_congr'
  intro i
  rw [← lateness_iff (base_depth h o (r+1))]
  have := base_bound U o (r+1) h i
  unfold level at *
  omega

end Deletion

end
end HilbertMetric.PolynomialFrame
