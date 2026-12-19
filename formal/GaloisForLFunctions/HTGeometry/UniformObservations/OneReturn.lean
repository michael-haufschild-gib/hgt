import GaloisForLFunctions.HTGeometry.UniformObservations.ClawCount

/-!
# One radial return decides composition and measures its failure

At a distinguished point set amplitude one, at its neighbours t and
elsewhere t². Under the pair test the scalar deficit is exactly the
number of ordered claws at that point times |t⁴ − t³|². At t = 2 this
is 64 per ordered claw. A maximal reading at any one point forces
composition, global order rigidity and the full law of rebracketing.
-/

open Finset Complex
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

open Activation

variable {E : Type*} {N : Set (Set E)} {x y a b : E}

def radial (N : Set (Set E)) (o : E) (t : ℂ) (x : E) : ℂ :=
  t ^ distance N o x

def contrast (t : ℂ) : ℝ := normSq (t^4 - t^3)

private theorem term (p : Opposite N x y a b) (q : Opposite N a b x y) (o : E) (t : ℂ) :
    normSq (radial N o t a * radial N o t b - radial N o t x * radial N o t y) =
      contrast t * (countCrossing N o x y + countCrossing N o y x +
        countCrossing N o a b + countCrossing N o b a) := by
  simp only [radial,← pow_add]
  by_cases e : distance N o x + distance N o y = distance N o a + distance N o b
  · have n := mt (distance_mismatch p q o).mpr (not_not.mpr e)
    obtain ⟨g,h,u,v⟩ := (show ¬ Crossing N o x y ∧ ¬ Crossing N o y x ∧
        ¬ Crossing N o a b ∧ ¬ Crossing N o b a by simpa only [not_or] using n)
    simp only [e,sub_self,map_zero,countCrossing,if_neg g,if_neg h,if_neg u,if_neg v,
      add_zero,mul_zero]
  have rev : normSq (t^3-t^4) = contrast t := by
    rw [← normSq_neg,neg_sub,contrast]
  simp only [countCrossing,crossing_iff p,crossing_iff p.flip,crossing_iff q,
    crossing_iff q.flip]
  rcases (distance_mismatch p q o).mp e with g|g|g|g
  · obtain ⟨l,r,u,v⟩ := (crossing_iff p).mp g
    simp [l,r,u,v,contrast]
  · obtain ⟨l,r,u,v⟩ := (crossing_iff p.flip).mp g
    simp [l,r,u,v,contrast]
  · obtain ⟨l,r,u,v⟩ := (crossing_iff q).mp g
    simp [l,r,u,v,rev]
  · obtain ⟨l,r,u,v⟩ := (crossing_iff q.flip).mp g
    simp [l,r,u,v,rev]

variable [Fintype E]

namespace Activation.Pairs

variable (h : Pairs N)

theorem radial_term (o : E) (t : ℂ) (p : E × E) :
    normSq (signal N (radial N o t) p.1 p.2 -
      radial N o t p.1 * radial N o t p.2) =
    contrast t * (countCrossing N o p.1 p.2 + countCrossing N o p.2 p.1 +
      countCrossing N o (h.perm p).1 (h.perm p).2 +
      countCrossing N o (h.perm p).2 (h.perm p).1) := by
  rw [h.signal_perm]
  have r : Related N p (h.perm p) := h.turns p
  rcases r with ⟨u,e⟩|⟨n,g,_⟩
  · have f : ¬ Crossing N o p.1 p.2 := fun a => a.misses u
    have k : ¬ Crossing N o p.2 p.1 := fun a => a.misses u.flip
    simp only [← e,sub_self,map_zero,countCrossing,if_neg f,if_neg k,add_zero,mul_zero]
  exact term (h.reciprocal n g) g o t

include h

/-- Every crossing contributes in both orders and on both sides of
an exchange. The deficit counts each unordered pair twice. -/
theorem radial_defect (o : E) (t : ℂ) :
    defect N (radial N o t) = 2 * (contrast t * (claws N o).card) := by
  let f := fun p : E × E => countCrossing N o p.1 p.2
  let g := fun p : E × E => countCrossing N o p.2 p.1
  have sf : (∑ p, f (h.perm p)) = ∑ p, f p := Equiv.sum_comp h.perm f
  have sg : (∑ p, g (h.perm p)) = ∑ p, g p := Equiv.sum_comp h.perm g
  have rev : (∑ p, g p) = ∑ p, f p := Equiv.sum_comp (Equiv.prodComm E E) f
  simp only [defect,h.radial_term,← Finset.mul_sum,sum_add_distrib,h.claw_count o]
  change contrast t * ((∑ p, f p) + (∑ p, g p) + (∑ p, f (h.perm p)) + (∑ p, g (h.perm p))) =
    2 * (contrast t * (2 * ∑ p, f p))
  rw [sf,sg,rev]
  ring

theorem radial_identity (o : E) (t : ℂ) :
    (mass (radial N o t))^2 - (returned N (radial N o t)).re =
      contrast t * (claws N o).card :=
  mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
    ((h.lossless.identity _).symm.trans (h.radial_defect o t))

theorem radial_two (o : E) :
    (mass (radial N o 2))^2 - (returned N (radial N o 2)).re =
      64 * (claws N o).card := by
  rw [h.radial_identity]
  have e : contrast 2 = 64 := by
    rw [contrast,show (2 : ℂ)^4 - 2^3 = 8 by norm_num,normSq_ofNat]
    norm_num
  rw [e]

theorem decides (o : E) :
    (returned N (radial N o 2)).re = (mass (radial N o 2))^2 ↔
      ∃ m, Binary.Responds N m := by
  rw [eq_comm,← sub_eq_zero,h.radial_two,mul_eq_zero,or_iff_right (by norm_num : (64 : ℝ) ≠ 0),
    Nat.cast_eq_zero,no_claws_iff,centre_iff h]

end Activation.Pairs

/-- Neither an oriented rule nor the assignment of two coordinates is
part of the measurements. -/
theorem one_return (o : E) :
    (Counts N ∧ (returned N (radial N o 2)).re = (mass (radial N o 2))^2) ↔
    ∃ m, Binary.Responds N m := by
  refine ⟨fun p => (p.1.pairs.decides o).mp p.2,?_⟩
  rintro ⟨m,h⟩
  exact ⟨h.pairs.lossless.counts,(h.pairs.decides o).mpr ⟨m,h⟩⟩

#print axioms Activation.Pairs.radial_defect
#print axioms Activation.Pairs.radial_identity
#print axioms Activation.Pairs.radial_two
#print axioms Activation.Pairs.decides
#print axioms one_return

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
