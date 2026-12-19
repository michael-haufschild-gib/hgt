import GaloisForLFunctions.HilbertMetric.Kernels.AncestorDivision
import GaloisForLFunctions.HilbertMetric.Kernels.ForcedSignals
import GaloisForLFunctions.HilbertMetric.Kernels.SourceProfile

/-!
# The exact continuation test

At positive height, a law can be refined s steps if and only
if it already contains every signal whose s-th shift is forced
at the proposed height. The same division test handles further
positive observations and any finite set of exclusions.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Deletion
open Memory

variable {L H U : Family ι} {o i : ι} {m n r : ℕ}


variable [Fintype ι] [DecidableEq ι] {s : ℕ} {F : Family ι}

theorem back_target (h : Depth N U) (o : ι) (e : Layer U r L) (f : Layer U (r+s) H) :
    H ≤ L ↔ shifted L s ≤ H := by
  rw [back_iff h o e f]
  obtain ⟨n,k,_⟩ := f.2.2.2
  obtain ⟨m,u,_⟩ := e.2.2.2
  constructor
  · intro he x hx
    obtain ⟨y,hy,rfl⟩ := (shifted_read _ _ _).mp hx
    exact (he.ge hy).2
  intro hs
  have le : L ≤ back U H s :=
    fun x hx => ⟨e.1 hx,hs ((shifted_read _ _ _).mpr ⟨x,hx,rfl⟩)⟩
  have hb := back_depth k h f.1 s
  have hv : outside o L = outside o (back U H s) :=
    le_antisymm (outside_mono o le) ((outside_mono o
      (show back U H s ≤ U from fun _ hx => hx.1)).trans (e.2.1 o).ge)
  refine le_antisymm ((coarsening_iff hb u hv le le_rfl).mpr ?_) le
  rw [back_length h k f.1,e.level h,f.level h]
  omega

theorem contains_join (h : Depth N U) (k : Depth n L) (v : Contains o r U F) (s : ℕ) :
    Contains o r U (F ⊔ shifted L s) := by
  have a := contains_depth h v
  have b := Attenuation.depth k s
  have m := (a.raise_order (le_max_left _ (n+s))).join
    (b.raise_order (le_max_right (r+N) _))
  have e : F ≤ F ⊔ shifted L s := le_sup_left
  exact ⟨m.1,e v.2.1,fun x hx y hy x0 y0 => e (v.2.2.1 x hx y hy x0 y0),
    fun x hx => e (v.2.2.2 x hx)⟩

/-- The base F may already include additional positive signals. -/
theorem continuation_test [Fintype κ] (h : Depth N U) (e : Layer U (r+1) L)
    (v : Contains o (r+1+s) U F) (hf : F ≤ U) (w : κ → VectorPolys ι) :
    (∃ H, Layer U (r+1+s) H ∧ H ≤ L ∧ F ≤ H ∧ ∀ j, w j ∉ H) ↔
      back U F s ≤ L ∧ ∀ j, w j ∉ F ⊔ shifted L s := by
  constructor
  · rintro ⟨H,f,hl,he,hw⟩
    have hb := (back_iff h o e f).mp hl
    have hu := (back_target h o e f).mp hl
    exact ⟨(back_mono he U s).trans hb.le,fun j hx => hw j (sup_le he hu hx)⟩
  rintro ⟨hb,hw⟩
  obtain ⟨m,k,_⟩ := e.2.2.2
  have vi := contains_join h k v s
  have le : F ⊔ shifted L s ≤ U := sup_le hf ((Attenuation.shifted_le k s).trans e.1)
  have eq : back U (F ⊔ shifted L s) s = L := (back_shift e.1 F s).trans (sup_eq_right.mpr hb)
  have full (i : ι) : level i (F ⊔ shifted L s) = r+1+s + level i U := by
    have g := back_length h (contains_depth h vi) le i s
    rw [eq,e.level h] at g
    omega
  obtain ⟨H,f,he,hw⟩ := avoid h vi le full w hw
  exact ⟨H,f,(back_target h o e f).mpr (le_sup_right.trans he),le_sup_left.trans he,hw⟩

theorem continuation_iff (h : Depth N U) (a : AlgebraMetric (metric N U))
    (hc : 3 ≤ Fintype.card ι) (o : ι) (e : Layer U (r+1) L) (s : ℕ) :
    (∃ H, Layer U (r+1+s) H ∧ H ≤ L) ↔ back U (base o (r+1+s) U) s ≤ L := by
  have f := continuation_test h e (spans o (r+1+s) U) (base_below h a o _)
    (fun j : Empty => j.elim)
  constructor
  · rintro ⟨H,k,he⟩
    exact (f.mp ⟨H,k,he,k.contains hc o,fun j => j.elim⟩).1
  intro hb
  obtain ⟨H,k,he,_⟩ := f.mpr ⟨hb,fun j => j.elim⟩
  exact ⟨H,k,he⟩

end Deletion

end
end HilbertMetric.PolynomialFrame
