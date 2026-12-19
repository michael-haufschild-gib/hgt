import GaloisForLFunctions.HTGeometry.UniformObservations.PairPolarization

/-!
# What two groups measure

On a compatible group the scalar counts the members. The mixed
term for disjoint groups, one compatible, counts the exclusions
between them. A product across an exchanged pair cannot contribute:
it would need two touching points in the compatible group.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Polar

open Activation

variable {E : Type*} [Fintype E] {N : Set (Set E)} {S T : Finset E} {x y : E}

def mask (S : Finset E) : E → ℂ := indicator (S : Set E)

omit [Fintype E] in
theorem mask_on (a : x ∈ S) : mask S x = 1 := if_pos a

omit [Fintype E] in
theorem mask_off (a : x ∉ S) : mask S x = 0 := if_neg a

theorem compatible_value (p : Pairs N) (s : Compatible N (S : Set E)) :
    returned N (mask S) = (S.card : ℂ) := by
  rw [returned_eq,Fintype.sum_prod_type]
  have row (x : E) :
      ∑ y, signal N (mask S) x y * conj (mask S x * mask S y) = if x ∈ S then 1 else 0 := by
    by_cases u : x ∈ S
    case neg => simp only [mask_off u,zero_mul,map_zero,mul_zero,sum_const_zero,if_neg u]
    rw [if_pos u,Fintype.sum_eq_single x]
    · rw [signal,Matrix.of_apply,if_pos (show Touch N x x from .inl rfl),mask_on u]
      simp
    intro y ne
    by_cases v : y ∈ S
    case neg => rw [mask_off v,mul_zero,map_zero,mul_zero]
    have n : ¬ Touch N x y := fun t => ne (s u v t).symm
    obtain ⟨a,b,g⟩ := p.partner n
    have out : a ∉ S := fun w => n ((s w u g.left.1) ▸ g.right.1)
    rw [(p.reciprocal n g).signal_eq g.1,mask_off out,zero_mul,zero_mul]
  simp only [row,sum_boole,filter_mem_eq_inter,univ_inter]

omit [Fintype E] in
theorem mixed_misses (s : Compatible N (S : Set E)) {a b : E}
    (n : ¬ Touch N x y) (g : Opposite N a b x y) (T : Finset E) :
    mixed (mask S) (mask T) (a,b) * conj (mixed (mask S) (mask T) (x,y)) = 0 := by
  by_cases inside : x ∈ S ∨ y ∈ S
  case neg =>
    obtain ⟨l,r⟩ := not_or.mp inside
    simp only [mixed,mask_off l,mask_off r,zero_mul,mul_zero,add_zero,map_zero]
  have away {u} (xu : Touch N x u) (uy : Touch N u y) : u ∉ S := by
    intro k
    rcases inside with l|r
    · exact n ((s k l xu.flip) ▸ uy)
    exact n ((s k r uy) ▸ xu)
  have na := away g.left.1.flip g.right.1
  have nb := away g.left.2 g.right.2.flip
  simp only [mixed,mask_off na,mask_off nb,zero_mul,mul_zero,add_zero]

def edge (N : Set (Set E)) (S T : Finset E) (x y : E) : ℂ :=
  if x ∈ S ∧ y ∈ T ∧ Touch N x y then 1 else 0

theorem mixed_entry (p : Pairs N) (s : Compatible N (S : Set E)) (d : Disjoint S T)
    (t : E × E) :
    mixed (mask S) (mask T) (p.perm t) * conj (mixed (mask S) (mask T) t) =
    edge N S T t.1 t.2 + edge N S T t.2 t.1 := by
  obtain ⟨x,y⟩ := t
  have f : Related N (x,y) (p.perm (x,y)) := p.turns _
  rcases f with ⟨u,e⟩|⟨n,g,_⟩
  · change Touch N x y at u
    rw [← e]
    have term (x y) : mask S x * mask T y =
        if x ∈ S ∧ y ∈ T then 1 else 0 := by
      by_cases i : x ∈ S <;> by_cases j : y ∈ T <;> simp [mask,indicator,i,j]
    simp only [mixed,mul_comm (mask T x),term,edge,u,u.flip,and_true]
    by_cases a : x ∈ S ∧ y ∈ T
    · have b : ¬(y ∈ S ∧ x ∈ T) := fun k => disjoint_left.mp d a.1 k.2
      rw [if_pos a,if_neg b,add_zero,map_one,one_mul]
    rw [if_neg a,zero_add]
    split <;> simp
  · change ¬ Touch N x y at n
    have r : ¬ Touch N y x := fun h => n h.flip
    simp only [edge,n,r,and_false,if_false,add_zero]
    exact mixed_misses s n g T

def contacts (N : Set (Set E)) (S T : Finset E) : ℂ :=
  ∑ x ∈ S, ∑ y ∈ T, if Touch N x y then 1 else 0

theorem edge_sum (N : Set (Set E)) (S T : Finset E) :
    ∑ t : E × E, edge N S T t.1 t.2 = contacts N S T := by
  rw [Fintype.sum_prod_type,contacts]
  symm
  trans ∑ x ∈ S, ∑ y, edge N S T x y
  · refine sum_congr rfl fun x u => ?_
    simp only [edge,u,true_and,ite_and,← sum_filter,filter_mem_eq_inter,univ_inter]
  · apply sum_subset (subset_univ S)
    intro x _ u
    simp only [edge,u,false_and,if_false,sum_const_zero]

omit [Fintype E] in
theorem contacts_swap (N : Set (Set E)) (S T : Finset E) :
    contacts N T S = contacts N S T := by
  rw [contacts,contacts,sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [touch_symm N y x]

theorem mixed_masks (p : Pairs N) (s : Compatible N (S : Set E)) (d : Disjoint S T) :
    pairing p (mixed (mask S) (mask T)) / 2 = contacts N S T := by
  have rev : ∑ t : E × E, edge N S T t.2 t.1 = ∑ t : E × E, edge N S T t.1 t.2 :=
    Equiv.sum_comp (Equiv.prodComm E E) (fun t => edge N S T t.1 t.2)
  simp only [pairing,mixed_entry p s d,sum_add_distrib,rev,edge_sum]
  ring

#print axioms compatible_value
#print axioms mixed_entry
#print axioms mixed_masks

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Polar
