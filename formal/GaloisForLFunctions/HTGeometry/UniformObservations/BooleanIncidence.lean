import GaloisForLFunctions.HTGeometry.UniformObservations.JordanTriple

/-!
# A linear extension of subset incidences is unique

Only values on indicator inputs are prescribed. No matrix product
or identity for nested products occurs in the extension problem.
A pair of sites supplies the cross term missing from the two singletons.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Quadratic

open Intrinsic

abbrev TripleOn (E : Type*) := (E → ℂ) → (E → ℂ) → (E → ℂ) → E → ℂ

variable {E : Type*} {N : Set (Set E)} {T U : TripleOn E}

/-- Symmetric superposition and agreement with the yes/no observations.
There is no identity relating two applications of the unknown operation. -/
structure FitsTable (N : Set (Set E)) (T : TripleOn E) : Prop where
  swap : ∀ x y z, T x y z = T z y x
  addL : ∀ a b c d, T (a+b) c d = T a c d + T b c d
  addM : ∀ a b c d, T a (b+c) d = T a b d + T a c d
  scaleL : ∀ (c : ℂ) x y z, T (c • x) y z = c • T x y z
  scaleM : ∀ (c : ℂ) x y z, T x (c • y) z = conj c • T x y z
  reads : ∀ (s : Set E) (i j : E), T (indicator s) (indicator {j}) (indicator s) i =
    if Gate N s i j then 1 else 0

variable [Fintype E]

private theorem extend (f g : (E → ℂ) → E → ℂ)
    (af : ∀ x y, f (x+y) = f x + f y) (ag : ∀ x y, g (x+y) = g x + g y)
    (site : ∀ (c : ℂ) (i : E), f (c • indicator {i}) = g (c • indicator {i}))
    (x : E → ℂ) : f x = g x := by
  have zero (k : (E → ℂ) → E → ℂ) (h : ∀ u v, k (u+v) = k u + k v) : k 0 = 0 := by
    have v := h 0 0
    rw [add_zero] at v
    exact add_left_cancel (v.symm.trans (add_zero _).symm)
  rw [← probe_sum x]
  apply sum_induction (fun i => x i • indicator {i}) (fun y => f y = g y)
  · intro u v p q
    rw [af,ag,p,q]
  · rw [zero f af,zero g ag]
  exact fun _ _ => site _ _

theorem add_second (N : Set (Set E)) (x y z : E → ℂ) :
    Q N x (y+z) = Q N x y + Q N x z := by
  funext i
  simp only [Q,Pi.add_apply,map_add,mul_add,sum_add_distrib]

namespace FitsTable

theorem on_mask (f : FitsTable N T) (s : Set E) (w : E → ℂ) :
    diagonalOf T (indicator s) w = Q N (indicator s) w := by
  refine extend (fun v => T (indicator s) v (indicator s)) (Q N (indicator s))
    (fun a b => f.addM _ a b _) (add_second _ _) ?_ w
  intro c j
  rw [f.scaleM,scale_second]
  congr 1
  funext i
  rw [f.reads,column,signal_mask]
  rfl

omit [Fintype E] in
theorem recover (f : FitsTable N T) : polarize (diagonalOf T) = T := by
  funext x y z
  have right (a b c d) : T a b (c+d) = T a b c + T a b d := by
    rw [f.swap,f.addL,f.swap c,f.swap d]
  have e : T (x+z) y (x+z) - T x y x - T z y z = (2 : ℂ) • T x y z := by
    rw [f.addL,right,right,f.swap z y x,two_smul]
    abel
  rw [polarize,diagonalOf,diagonalOf,diagonalOf,e,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

omit [Fintype E] in
theorem two_sites {i k : E} (n : i ≠ k) :
    indicator {i} + indicator {k} = indicator {i,k} := by
  funext x
  by_cases t : x = i
  · subst x
    simp [indicator,n]
  by_cases u : x = k <;> simp [indicator,t,u,Ne.symm n]

theorem at_sites (f : FitsTable N T) (g : FitsTable N U) (i k : E) (y : E → ℂ) :
    T (indicator {i}) y (indicator {k}) = U (indicator {i}) y (indicator {k}) := by
  by_cases n : i = k
  · subst k
    exact (f.on_mask {i} y).trans (g.on_mask {i} y).symm
  rw [← f.recover,← g.recover,polarize,polarize,two_sites n]
  simp only [f.on_mask,g.on_mask]

theorem unique (f : FitsTable N T) (g : FitsTable N U) : T = U := by
  have propagate (z y : E → ℂ) (same : ∀ i, T (indicator {i}) y z = U (indicator {i}) y z)
      (x : E → ℂ) : T x y z = U x y z := by
    refine extend (fun a => T a y z) (fun a => U a y z)
      (fun a b => f.addL a b y z) (fun a b => g.addL a b y z) ?_ x
    intro c i
    rw [f.scaleL,g.scaleL,same]
  funext x y z
  refine propagate z y ?_ x
  intro i
  rw [f.swap,g.swap]
  exact propagate _ _ (fun k => f.at_sites g k i y) z

end FitsTable

#print axioms FitsTable.on_mask
#print axioms FitsTable.at_sites
#print axioms FitsTable.unique

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Quadratic
