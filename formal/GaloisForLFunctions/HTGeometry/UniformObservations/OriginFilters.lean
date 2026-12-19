import GaloisForLFunctions.HTGeometry.UniformObservations.SymmetryOrbits

/-!
# The two filters of a reference event

The ternary law with the reference entered twice gives the projections
to its row and column. A linear symmetry fixing the reference either
preserves these two operators or interchanges them. In the latter
case their ranges are linearly equivalent, so the rectangle is square.
-/

open Finset
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Motion

open Mixture Intrinsic

variable {E : Type*}

section Slices

variable {I J K L : Type*} [DecidableEq I] (p : E ≃ I × J) (i : I)

def slice (z : E → ℂ) (x : E) := if (p x).1 = i then z x else 0

def place : (J → ℂ) →ₗ[ℂ] (E → ℂ) where
  toFun z x := if (p x).1 = i then z (p x).2 else 0
  map_add' z w := by
    funext x
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' r z := by
    funext x
    simp only [Pi.smul_apply,RingHom.id_apply]
    split <;> simp

def read : (E → ℂ) →ₗ[ℂ] (J → ℂ) where
  toFun z j := z (p.symm (i,j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_place (z : J → ℂ) : read p i (place p i z) = z := by
  funext j
  change (if (p (p.symm (i,j))).1 = i then z (p (p.symm (i,j))).2 else 0) = z j
  rw [p.apply_symm_apply,if_pos rfl]

theorem place_read (z : E → ℂ) : place p i (read p i z) = slice p i z := by
  funext x
  change (if (p x).1 = i then z (p.symm (i,(p x).2)) else 0) =
    (if (p x).1 = i then z x else 0)
  split
  · next h => rw [← h,Prod.mk.eta,p.symm_apply_apply]
  rfl

theorem slice_place (z : J → ℂ) : slice p i (place p i z) = place p i z := by
  rw [← place_read,read_place]

theorem slice_dim [DecidableEq K] [Fintype J] [Fintype L] (q : E ≃ K × L) (k : K)
    (e : (E → ℂ) ≃ₗ[ℂ] (E → ℂ)) (g : ∀ z, e (slice p i z) = slice q k (e z)) :
    Fintype.card J = Fintype.card L := by
  let u := (read q k).comp (e.toLinearMap.comp (place p i))
  have eq (z : J → ℂ) : place q k (u z) = e (place p i z) := by
    change place q k (read q k (e (place p i z))) = _
    rw [place_read,← g,slice_place]
  have bij : Function.Bijective u := by
    constructor
    · intro z w h
      have f := congrArg (place q k) h
      rw [eq,eq,e.injective.eq_iff] at f
      rw [← read_place p i z,← read_place p i w,f]
    intro w
    obtain ⟨z,hz⟩ := e.surjective (place q k w)
    refine ⟨read p i z,?_⟩
    have f := eq (read p i z)
    rw [place_read,g,hz,slice_place] at f
    exact (read_place q k _).symm.trans ((congrArg (read q k) f).trans (read_place q k _))
  have t := (LinearEquiv.ofBijective u bij).finrank_eq
  rwa [Module.finrank_pi,Module.finrank_pi] at t

end Slices

variable [Fintype E] {N : Set (Set E)} {m : E → E → E} (h : Binary.Responds N m)

def first (m : E → E → E) (o : E) (z : E → ℂ) := contract m (point o) (point o) z
def last (m : E → E → E) (o : E) (z : E → ℂ) := contract m z (point o) (point o)

theorem first_eq (o : E) (z : E → ℂ) (x : E) :
    first m o z x = if h.roles.row x = h.roles.row o then z x else 0 := by
  rw [first,contract,Fintype.sum_eq_single o]
  · rw [point_self,map_one,mul_one]
    have iff : h.roles.row x = h.roles.row o ↔ m x o = o := Quotient.eq
    by_cases eq : h.roles.row x = h.roles.row o
    · rw [if_pos eq,iff.mp eq,h.symm (iff.mp eq),point_self,one_mul]
    rw [if_neg eq,show point o (m x o) = 0 from if_neg (mt iff.mpr eq),zero_mul]
  intro y n
  rw [show point o y = 0 from if_neg n,map_zero,mul_zero,zero_mul]

theorem last_eq (o : E) (z : E → ℂ) (x : E) :
    last m o z x = if h.roles.col x = h.roles.col o then z x else 0 := by
  rw [last,contract,Fintype.sum_eq_single o]
  · rw [point_self,map_one,mul_one]
    have iff : h.roles.col x = h.roles.col o ↔ m o x = o := Quotient.eq
    by_cases eq : h.roles.col x = h.roles.col o
    · have d : m x o = x := h.reversed.symm (x := x) (y := o) (iff.mp eq)
      rw [if_pos eq,iff.mp eq,d,point_self,mul_one]
    rw [if_neg eq,show point o (m o x) = 0 from if_neg (mt iff.mpr eq),mul_zero]
  intro y n
  rw [show point o y = 0 from if_neg n,map_zero,mul_zero,zero_mul]

theorem change_ends (o : E) {e : (E → ℂ) ≃ₗ[ℂ] (E → ℂ)}
    (u : ∀ z, e (first m o z) = last m o (e z)) :
    Fintype.card h.roles.L = Fintype.card h.roles.R := by
  symm
  apply slice_dim h.chart (h.roles.row o) (h.chart.trans (Equiv.prodComm _ _))
    (h.roles.col o) e
  have a (z : E → ℂ) : slice h.chart (h.roles.row o) z = first m o z := by
    funext x
    rw [first_eq h,slice,h.chart_eq]
  intro z
  rw [a,u]
  funext x
  rw [last_eq h,slice,Equiv.trans_apply,h.chart_eq,Equiv.prodComm_apply]
  rfl

theorem filter_action {o : E} {e : (E → ℂ) ≃ₗ[ℂ] (E → ℂ)}
    (f : Keeps (accepted (returned N)) e) (p : e (point o) = point o) :
    ((∀ z, e (first m o z) = first m o (e z)) ∧
      (∀ z, e (last m o z) = last m o (e z))) ∨
    (Fintype.card h.roles.L = Fintype.card h.roles.R ∧
      (∀ z, e (first m o z) = last m o (e z)) ∧
      (∀ z, e (last m o z) = first m o (e z))) := by
  rcases ((equivalence_iff h h e).mp f).2 with a|a
  · left
    constructor <;> intro z <;> simp only [first,last,← a,p]
  have g (z : E → ℂ) : e (first m o z) = last m o (e z) := by
    rw [first,last,← a,p]
  exact .inr ⟨change_ends h o g,g,fun z => by rw [first,last,← a,p]⟩

#print axioms slice_dim
#print axioms first_eq
#print axioms last_eq
#print axioms change_ends
#print axioms filter_action

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Motion
