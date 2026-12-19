import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar.Polynomial
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Simultaneously separating all moment polynomials

There are finitely many possible moment polynomials at each order, even
though the spectra range over an uncountable set. Their pairwise differences
give one polynomial whose nonvanishing suffices for separation. The positive
integer grid works at bounded order. A dense set of weights works at all orders.
-/

open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar

open Finset MvPolynomial

variable {X : Type*} [Fintype X] [DecidableEq X]

private def possibilities (X : Type*) [Fintype X] [DecidableEq X] (m : ℕ) :
    Finset (MvPolynomial X ℝ) :=
  (pairs X m).powerset.image fun s =>
    ∑ u ∈ s, monomial (Finsupp.equivFunOnFinite.symm (u.1 + u.2)) (factor m u)

private theorem possible (A : (X → ℤ) →+ ℝ) (m : ℕ) :
    polynomial A m ∈ possibilities X m := by
  let h := fun u : Pair X => Accept A (delta u)
  refine mem_image.mpr ⟨(pairs X m).filter h,mem_powerset.mpr (filter_subset _ _),?_⟩
  rw [sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases e : Accept A (delta u) <;> simp [indicator,e]

/-- A sufficient test for a preparation, independent of any particular Hamiltonian. -/
private def test (X : Type*) [Fintype X] [DecidableEq X] (m : ℕ) : MvPolynomial X ℝ :=
  ∏ p ∈ possibilities X m, ∏ q ∈ possibilities X m, if p = q then 1 else p - q

private theorem test_ne (X : Type*) [Fintype X] [DecidableEq X] (m : ℕ) : test X m ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro p _
  apply prod_ne_zero_iff.mpr
  intro q _
  split
  · exact one_ne_zero
  next n => exact sub_ne_zero.mpr n

/-- Evaluation distinguishes all possible moments at this order. -/
def Separating (w : X → ℝ) (m : ℕ) : Prop :=
  ∀ A B : (X → ℤ) →+ ℝ, eval w (polynomial A m) = eval w (polynomial B m) →
    polynomial A m = polynomial B m

private theorem separating_of_test {w : X → ℝ} {m : ℕ}
    (h : eval w (test X m) ≠ 0) : Separating w m := by
  intro A B a
  simp only [test,map_prod,prod_ne_zero_iff] at h
  by_contra n
  have p := h _ (possible A m) _ (possible B m)
  rw [if_neg n,map_sub,a,sub_self] at p
  exact p rfl

/-- One integer vector separates all scalar moments through order N. -/
theorem integer_preparation (X : Type*) [Fintype X] [DecidableEq X] (N : ℕ) :
    ∃ w : X → ℕ, (∀ i, 0 < w i) ∧ ∀ m ≤ N, Separating (fun i => (w i : ℝ)) m := by
  let P := ∏ m ∈ range (N+1), test X m
  have nz : P ≠ 0 := prod_ne_zero_iff.mpr fun m _ => test_ne X m
  obtain ⟨w,pos,a⟩ : ∃ w : X → ℕ, (∀ i, 0 < w i) ∧ eval (fun i => (w i : ℝ)) P ≠ 0 := by
    by_contra! f
    exact nz (grid_ext fun w hw => by rw [map_zero,f w hw])
  refine ⟨w,pos,fun m hm => separating_of_test ?_⟩
  unfold P at a
  rw [map_prod] at a
  exact prod_ne_zero_iff.mp a m (mem_range.mpr (by omega))

omit [Fintype X] in
private theorem nonzero_dense {p : MvPolynomial X ℝ} (hp : p ≠ 0) :
    Dense {w | eval w p ≠ 0} := by
  apply dense_iff_inter_open.mpr
  rintro U o ⟨x,hx⟩
  obtain ⟨I,u,a,b⟩ := isOpen_pi_iff.mp o x hx
  let v := fun i => if i ∈ I then u i else Set.univ
  have inf (i : X) : (v i).Infinite := by
    by_cases m : i ∈ I
    · obtain ⟨e,pe,sub⟩ := Metric.isOpen_iff.mp (a i m).1 _ (a i m).2
      rw [Real.ball_eq_Ioo] at sub
      rw [show v i = u i from if_pos m]
      exact (Set.Ioo_infinite ((sub_lt_self _ pe).trans (lt_add_of_pos_right _ pe))).mono sub
    rw [show v i = Set.univ from if_neg m]
    exact Set.infinite_univ
  by_contra n
  apply hp
  apply MvPolynomial.funext_set v inf
  intro w hw
  rw [map_zero]
  have h : w ∈ U := by
    apply b
    intro i hi
    have d := hw i (Set.mem_univ _)
    rwa [show v i = u i from if_pos hi] at d
  exact by_contra fun k => n ⟨w,h,k⟩

/-- Dense simultaneous separation, over all spectra and all orders. -/
theorem dense_separating (X : Type*) [Fintype X] [DecidableEq X] :
    Dense {w : X → ℝ | ∀ m, Separating w m} := by
  let D := fun m => {w : X → ℝ | eval w (test X m) ≠ 0}
  have openD (m : ℕ) : IsOpen (D m) :=
    isOpen_ne_fun (test X m).continuous_eval continuous_const
  have denseD (m : ℕ) : Dense (D m) := nonzero_dense (test_ne X m)
  have dense := dense_iInter_of_isOpen_nat openD denseD
  apply dense_iff_inter_open.mpr
  intro U o n
  obtain ⟨w,h,k⟩ := dense.inter_open_nonempty U o n
  exact ⟨w,h,fun m => separating_of_test (Set.mem_iInter.mp k m)⟩

/-- The populations before normalization may be chosen in any prescribed open box. -/
theorem box_preparation (a b : X → ℝ) (d : ∀ i, a i < b i) :
    ∃ w : X → ℝ, (∀ i, a i < w i ∧ w i < b i) ∧ ∀ m, Separating w m := by
  let U := Set.univ.pi fun i => Set.Ioo (a i) (b i)
  have o : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have n : U.Nonempty := Set.pi_nonempty_iff.mpr fun i => by
    obtain ⟨x,h⟩ := Set.nonempty_Ioo.mpr (d i)
    exact ⟨x,fun _ => h⟩
  obtain ⟨w,x,y⟩ := (dense_separating X).inter_open_nonempty U o n
  exact ⟨w,fun i => x i (Set.mem_univ i),y⟩

#print axioms integer_preparation
#print axioms dense_separating
#print axioms box_preparation

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar
