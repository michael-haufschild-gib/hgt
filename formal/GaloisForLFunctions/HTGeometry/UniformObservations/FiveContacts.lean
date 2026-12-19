import GaloisForLFunctions.HTGeometry.UniformObservations.MaskPairing
import GaloisForLFunctions.HTGeometry.UniformObservations.Crossing

/-!
# A pair and a triple with five contacts

In an inconsistent lossless geometry, every point lies in a compatible
triple joined by five exclusions to a disjoint compatible pair.
The two indicator vectors then have self-returns two and three, with
mixed value five. This exceeds the Cauchy bound since 25 > 4 · 6.
-/

open Finset Complex
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Polar

open Activation

variable {E : Type*} {N : Set (Set E)} {o x y a b : E}

theorem pair_ok (n : ¬ Touch N x y) : Compatible N (({x,y} : Finset E) : Set E) := by
  intro i u j v t
  simp only [mem_coe,mem_insert,mem_singleton] at u v
  rcases u with rfl|rfl <;> rcases v with rfl|rfl
  · rfl
  · exact (n t).elim
  · exact (n t.flip).elim
  · rfl

theorem triple_ok (ab : ¬ Touch N a b) (oa : ¬ Touch N o a) (ob : ¬ Touch N o b) :
    Compatible N (({o,a,b} : Finset E) : Set E) := by
  intro i u j v t
  simp only [mem_coe,mem_insert,mem_singleton] at u v
  rcases u with rfl|rfl|rfl <;> rcases v with rfl|rfl|rfl <;>
    first | rfl | exact (oa t).elim | exact (oa t.flip).elim | exact (ob t).elim |
      exact (ob t.flip).elim | exact (ab t).elim | exact (ab t.flip).elim

theorem groups (q : Opposite N x y a b) (d : ¬ Touch N a b) (t : Crossing N o x y) :
    ∃ S T : Finset E, o ∈ T ∧ S.card = 2 ∧ T.card = 3 ∧
      Compatible N (S : Set E) ∧ Compatible N (T : Set E) ∧
      Disjoint S T ∧ contacts N S T = 5 := by
  obtain ⟨r,s,u,v⟩ := (crossing_iff q).mp t
  have xo := (distance_one.mp r).1.symm
  have yo : y ≠ o := fun e => t.2.1 (.inl e.symm)
  have oa := distance_two.mp u
  have ob := distance_two.mp v
  have xa : x ≠ a := fun e => q.1 (e.symm ▸ q.left.2)
  have xb : x ≠ b := fun e => q.1 (e.symm ▸ q.right.2)
  have ya : y ≠ a := fun e => q.1 (e.symm ▸ q.left.1)
  have yb : y ≠ b := fun e => q.1 (e.symm ▸ q.right.1)
  have xy : x ≠ y := fun e => q.1 (.inl e)
  have ab : a ≠ b := fun e => d (.inl e)
  have out : o ∉ ({a,b} : Finset E) := by
    rw [mem_insert,mem_singleton]
    exact fun h => h.elim (fun f => oa (.inl f)) (fun f => ob (.inl f))
  refine ⟨{x,y},{o,a,b},mem_insert_self _ _,card_pair xy,?_,pair_ok q.1,
    triple_ok d oa ob,?_,?_⟩
  · rw [card_insert_of_notMem out,card_pair ab]
  · rw [disjoint_left]
    intro i h
    rw [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp [xo,yo,xa,xb,ya,yb]
  · have ny : ¬ Touch N y o := fun e => t.2.1 e.flip
    rw [contacts,sum_pair xy,sum_insert out,sum_insert out,sum_pair ab,sum_pair ab]
    rw [if_pos t.1.flip,if_pos q.left.1,if_pos q.right.1,if_neg ny,
      if_pos q.left.2.flip,if_pos q.right.2.flip]
    norm_num

theorem at_every_point (p : Pairs N) (bad : ¬ ∃ m, Binary.Responds N m) (o : E) :
    ∃ S T : Finset E, o ∈ T ∧ S.card = 2 ∧ T.card = 3 ∧
      Compatible N (S : Set E) ∧ Compatible N (T : Set E) ∧
      Disjoint S T ∧ contacts N S T = 5 := by
  have n := mt (centre_iff p o).mp bad
  push Not at n
  obtain ⟨x,i,j,h⟩ := n
  obtain ⟨y,q⟩ := p.second h.2.2.2.1 h.2.1.flip h.2.2.1
  have t := (crossing_iff_claw q h.2.2.2.1).mpr h
  obtain ⟨u,v,r⟩ := p.partner t.misses
  exact groups (p.reciprocal t.misses r) r.1 t

variable [Fintype E]

theorem grouped_readings (p : Pairs N) (bad : ¬ ∃ m, Binary.Responds N m) :
    ∃ S T : Finset E, S.card = 2 ∧ T.card = 3 ∧ Disjoint S T ∧
      returned N (mask S) = 2 ∧ returned N (mask T) = 3 ∧
      pairing p (mixed (mask S) (mask T)) / 2 = 5 ∧
      pairing p (mixed (mask T) (mask S)) / 2 = 5 := by
  have ne : Nonempty E := by
    by_contra e
    exact bad ⟨fun x _ => x,fun x => (e ⟨x⟩).elim,fun x => (e ⟨x⟩).elim,
      fun x => (e ⟨x⟩).elim⟩
  obtain ⟨o⟩ := ne
  obtain ⟨S,T,_,a,b,u,v,d,g⟩ := at_every_point p bad o
  exact ⟨S,T,a,b,d,by rw [compatible_value p u,a]; norm_num,
    by rw [compatible_value p v,b]; norm_num,(mixed_masks p u d).trans g,
    (mixed_masks p v d.symm).trans ((contacts_swap N S T).trans g)⟩

#print axioms groups
#print axioms at_every_point
#print axioms grouped_readings

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Polar
