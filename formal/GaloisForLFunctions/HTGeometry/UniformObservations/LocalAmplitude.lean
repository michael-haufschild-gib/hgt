import GaloisForLFunctions.HTGeometry.UniformObservations.OneReturn

/-!
# Reconstructing the full-amplitude locus from a neighbourhood

The scalar return detects each excluded pair. Once its maximum is
attained on one radial input, every assignment on the neighbourhood of
any point, nonzero at the point, extends uniquely to a maximizing input.
Conversely this extension property even at just one point suffices.
No observer, pair of coordinate spaces, or orientation is chosen.
-/

open Finset Complex
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

open Activation

variable {E : Type*} [Fintype E] {N : Set (Set E)} {o x y : E} {z w : E → ℂ}

/-- The readings touching the reference point, including its own reading. -/
def Agrees (N : Set (Set E)) (o : E) (u v : E → ℂ) : Prop :=
  ∀ x, Touch N o x → u x = v x

/-- The only candidate for an extension. For a far vertex only the
common neighbours enter this formula. -/
def extendAt (N : Set (Set E)) (o : E) (u : E → ℂ) (x : E) := signal N u o x / u o

theorem extendAt_local (p : Agrees N o w z) : extendAt N o w = extendAt N o z := by
  funext x
  rw [extendAt,extendAt,p o (.inl rfl)]
  congr 1
  rw [signal,signal,Matrix.of_apply,Matrix.of_apply]
  split
  · next t => rw [p _ t,p _ (.inl rfl)]
  · exact prod_congr rfl fun i h => p _ (mem_filter.mp h).2.1

theorem extendAt_agrees (N : Set (Set E)) (n : z o ≠ 0) :
    Agrees N o (extendAt N o z) z := by
  intro a t
  rw [extendAt,signal,Matrix.of_apply,if_pos t,div_eq_iff n,mul_comm]

theorem Fixed.determined (f : Fixed N w) (n : z o ≠ 0) (e : Agrees N o w z) :
    w = extendAt N o z := by
  rw [← extendAt_local e]
  funext x
  rw [extendAt,f,e _ (.inl rfl),eq_div_iff n,mul_comm]

theorem Binary.Responds.extends_fixed {m : E → E → E} (h : Binary.Responds N m)
    (o : E) (z : E → ℂ) : Fixed N (extendAt N o z) := by
  intro x y
  rw [h.signal_eq]
  simp only [extendAt,h.signal_eq,(h.collapse _ _ _).1,(h.collapse _ _ _).2]
  ring

def FreeAt (N : Set (Set E)) (o : E) : Prop :=
  ∀ z : E → ℂ, z o ≠ 0 → ∃! w, Agrees N o w z ∧ (returned N w).re = (mass w)^2

theorem Binary.Responds.free {m : E → E → E} (h : Binary.Responds N m) (o : E) :
    FreeAt N o := by
  intro z n
  refine ⟨extendAt N o z,⟨extendAt_agrees N n,
    (h.pairs.lossless.maximal_iff _).mpr (h.extends_fixed o z)⟩,?_⟩
  rintro u ⟨e,f⟩
  exact ((h.pairs.lossless.maximal_iff _).mp f).determined n e

namespace Activation.Pairs

variable (h : Pairs N)
include h

/-- At every reference point the candidate extension of the three-level
input is that input itself, even if the graph fails the triple test. -/
theorem radial_candidate (o : E) (t : ℂ) :
    extendAt N o (radial N o t) = radial N o t := by
  have d : radial N o t o = 1 := by rw [radial,distance_zero.mpr rfl,pow_zero]
  funext x
  by_cases u : Touch N o x
  · exact extendAt_agrees N (d.trans_ne one_ne_zero) _ u
  obtain ⟨a,b,p⟩ := h.partner u
  have da : distance N o a = 1 :=
    distance_one.mpr ⟨fun e => u (e.symm ▸ p.right.1),p.left.1.flip⟩
  have db : distance N o b = 1 :=
    distance_one.mpr ⟨fun e => u (e.symm ▸ p.right.2.flip),p.left.2⟩
  rw [extendAt,d,div_one,(h.reciprocal u p).signal_eq p.1,radial,radial,radial,
    da,db,distance_two.mpr u,pow_one,pow_two]

theorem free_iff (o : E) : FreeAt N o ↔ ∃ m, Binary.Responds N m := by
  constructor
  · intro f
    have n : radial N o 2 o ≠ 0 := by
      rw [radial,distance_zero.mpr rfl,pow_zero]
      exact one_ne_zero
    obtain ⟨w,⟨e,g⟩,_⟩ := f _ n
    have eq := ((h.lossless.maximal_iff _).mp g).determined n e
    rw [h.radial_candidate] at eq
    exact (h.decides o).mp (eq ▸ g)
  · rintro ⟨_,p⟩
    exact p.free o

/-- A phase flip of all neighbours of the centre is enough. The input
mass is independent of the unknown numbers of points in each layer. -/
theorem sign_return (o : E) :
    (Fintype.card E : ℝ)^2 - (returned N (radial N o (-1))).re =
      4 * (claws N o).card := by
  have u : mass (radial N o (-1)) = (Fintype.card E : ℝ) := by
    simp only [mass,radial,map_pow,normSq_neg,normSq_one,one_pow,sum_const,
      card_univ,nsmul_eq_mul,mul_one]
  have eq : contrast (-1) = 4 := by
    rw [contrast,show (-1 : ℂ)^4-(-1)^3 = 2 by norm_num,normSq_ofNat]
    norm_num
  rw [← u,h.radial_identity,eq]

theorem signs_decide (o : E) :
    (returned N (radial N o (-1))).re = (Fintype.card E : ℝ)^2 ↔
      ∃ m, Binary.Responds N m := by
  rw [eq_comm,← sub_eq_zero,h.sign_return,mul_eq_zero,or_iff_right (by norm_num : (4 : ℝ) ≠ 0),
    Nat.cast_eq_zero,no_claws_iff,centre_iff h]

/-- A two-point test of the scalar alone recovers the exclusion graph. -/
theorem probe_pair (x y : E) :
    (returned N (indicator {x,y})).re = (mass (indicator {x,y}))^2 ↔ Touch N x y := by
  rw [h.lossless.maximal_iff]
  constructor
  · intro f
    by_contra n
    obtain ⟨a,b,p⟩ := h.partner n
    have na : a ∉ ({x,y} : Set E) := by
      rw [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro (rfl|rfl)
      · exact n p.right.1
      · exact n p.left.1.flip
    have u := f x y
    rw [(h.reciprocal n p).signal_eq p.1,indicator,if_neg na,zero_mul] at u
    simp [indicator] at u
  · intro t a b
    by_cases u : Touch N a b
    · rw [signal,Matrix.of_apply,if_pos u]
    obtain ⟨i,j,p⟩ := h.partner u
    have out {r s} (e : ¬ Touch N r s) :
        indicator {x,y} r * indicator {x,y} s = 0 := by
      by_cases v : r ∈ ({x,y} : Set E)
      · have g : s ∉ ({x,y} : Set E) := by
          intro w
          simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at v w
          rcases v with rfl|rfl <;> rcases w with rfl|rfl
          · exact e (.inl rfl)
          · exact e t
          · exact e t.flip
          · exact e (.inl rfl)
        rw [indicator,indicator,if_neg g,mul_zero]
      rw [indicator,if_neg v,zero_mul]
    rw [(h.reciprocal u p).signal_eq p.1,out p.1,out u]

end Activation.Pairs

theorem readings_determine {M : Set (Set E)} (p : Pairs N) (q : Pairs M)
    (e : ∀ x y : E, (returned N (indicator {x,y})).re = (returned M (indicator {x,y})).re)
    (x y : E) : Touch N x y ↔ Touch M x y := by
  rw [← p.probe_pair,← q.probe_pair,e]

#print axioms Fixed.determined
#print axioms Binary.Responds.extends_fixed
#print axioms Activation.Pairs.free_iff
#print axioms Activation.Pairs.sign_return
#print axioms Activation.Pairs.probe_pair
#print axioms readings_determine

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
