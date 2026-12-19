import GaloisForLFunctions.HilbertMetric.Kernels.CentredProducts
import GaloisForLFunctions.HilbertMetric.Kernels.OmissionWidth

/-!
# A canonical lower bound for each height

Given the compatibility algebra C and a site o, take the span of
the diagonal, products of signals vanishing at o, and X^r C. This
algebra can be formed before choosing any law at height r. Every
intermediate polynomial submodule is again an algebra.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Deletion
open Memory

variable {L H U : Family ι} {o i : ι} {m n r : ℕ}

def Contains (o : ι) (r : ℕ) (U L : Family ι) : Prop :=
  (∀ (p : ℝ[X]) (v : VectorPolys ι), v ∈ L → p • v ∈ L) ∧
  (1 : VectorPolys ι) ∈ L ∧
  (∀ x ∈ U, ∀ y ∈ U, x o = 0 → y o = 0 → x*y ∈ L) ∧
  Absorbs L U r

/-- The polynomial span of the three required kinds of signal. -/
def base (o : ι) (r : ℕ) (U : Family ι) : Family ι where
  carrier := {x | ∀ L, Contains o r U L → x ∈ L}
  zero_mem' L _ := L.zero_mem
  add_mem' hx hy L h := L.add_mem (hx L h) (hy L h)
  smul_mem' c _ hx L h := L.smul_mem c (hx L h)

theorem smallest (h : Contains o r U L) : base o r U ≤ L := fun _ hx => hx L h

theorem spans (o : ι) (r : ℕ) (U : Family ι) : Contains o r U (base o r U) :=
  ⟨fun p v hv L h => h.1 p v (hv L h),fun _ h => h.2.1,
   fun x hx y hy hx' hy' _ h => h.2.2.1 x hx y hy hx' hy',
   fun x hx _ h => h.2.2.2 x hx⟩

theorem base_depth (h : Depth N U) (o : ι) (r : ℕ) :
    Depth (r+N) (base o r U) := by
  refine ⟨(spans o r U).1,fun x => ?_⟩
  rw [pow_add,mul_smul]
  exact (spans o r U).2.2.2 _ (h.2 x)

variable [Fintype ι] [DecidableEq ι]

theorem base_below (h : Depth N U) (a : AlgebraMetric (metric N U)) (o : ι) (r : ℕ) :
    base o r U ≤ U := by
  obtain ⟨hu,hm⟩ := (algebra_metric h).mp a
  exact smallest ⟨h.1,hu,fun x hx y hy _ _ => hm x hx y hy,fun x hx => h.1 _ x hx⟩

theorem base_interval (h : Depth N L) (e : base o r U ≤ L) (f : L ≤ U) :
    AlgebraMetric (metric N L) := by
  obtain ⟨_,hu,hm,_⟩ := spans o r U
  exact square_sufficient h o (e hu) fun x hx y hy x0 y0 =>
    e (hm x (f hx) y (f hy) x0 y0)

theorem base_algebra (h : Depth N U) (a : AlgebraMetric (metric N U)) (o : ι) (r : ℕ) :
    AlgebraMetric (metric (r+N) (base o r U)) :=
  base_interval (base_depth h o r) le_rfl (base_below h a o r)

/-- Descendants with prescribed deletion images, exactly r levels
stricter than U. U need not be the root of the whole tree. -/
def Layer (U : Family ι) (r : ℕ) (L : Family ι) :=
  L ≤ U ∧ Same L U ∧ lag L U = r ∧ ∃ N, Depth N L ∧ AlgebraMetric (metric N L)

theorem Layer.contains (e : Layer U r L) (hc : 3 ≤ Fintype.card ι) (o : ι) :
    base o r U ≤ L := by
  obtain ⟨_,s,hr,n,k,b⟩ := e
  refine smallest ⟨k.1,((algebra_metric k).mp b).1,?_,hr ▸ absorbs_lag k U⟩
  exact fun x hx y hy => square_forced k b hc (s.le_root hx) (s.le_root hy)

theorem Layer.level (e : Layer U r L) (h : Depth N U) (i : ι) :
    Deletion.level i L = r + Deletion.level i U := by
  obtain ⟨f,s,hr,n,k,_⟩ := e
  have p := levels (k.raise_order (le_max_left n N)) (h.raise_order (le_max_right n N)) (s i)
  rw [sup_eq_right.mpr f,hr] at p
  exact p.symm

theorem Layer.loss (e : Layer U r L) (h : Depth N U) (i : ι) :
    PolynomialFrame.loss L = r + PolynomialFrame.loss U := by
  obtain ⟨f,s,hr,n,k,_⟩ := e
  have p := distance (k.raise_order (le_max_left n N)) (h.raise_order (le_max_right n N)) (s i)
  rw [sup_eq_right.mpr f,hr] at p
  exact p.symm

omit [Fintype ι] in
theorem base_bound (U : Family ι) (o : ι) (r : ℕ) (h : Depth N U) (i : ι) :
    level i (base o r U) ≤ r + level i U := by
  apply lateness_le
  rw [pow_add,mul_smul]
  exact (spans o r U).2.2.2 _ (at_lateness h (mark i))

theorem Layer.full_strings (e : Layer U r L) (hc : 3 ≤ Fintype.card ι) (h : Depth N U)
    (o i : ι) : Deletion.level i (base o r U) = r + Deletion.level i U :=
  le_antisymm (base_bound U o r h i)
    ((e.level h i).symm.le.trans (level_anti (base_depth h o r) i (e.contains hc o)))

end Deletion

end
end HilbertMetric.PolynomialFrame
