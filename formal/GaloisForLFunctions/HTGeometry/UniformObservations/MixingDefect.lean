import GaloisForLFunctions.HTGeometry.UniformObservations.Acceptance
import GaloisForLFunctions.HTGeometry.UniformObservations.Crossing

/-!
# A midpoint strictly above both endpoints

If reversible exchanges cannot be oriented, a square has a fifth
point touching just one of its corners. On these five sites the
return reduces to a quartic in three real variables. Opposite
perturbations both lower it, with integral gaps 399 and 199.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Mixture

open Activation

variable {E : Type*} {N : Set (Set E)} {x y a b o : E}

def patch (x y a b o : E) (s t k : ℝ) (i : E) : ℂ :=
  if i = x then s else if i = y then s else
  if i = a then t else if i = b then t else if i = o then k else 0

theorem patch_add (x y a b o : E) (s t k u v w : ℝ) :
    patch x y a b o s t k + patch x y a b o u v w =
      patch x y a b o (s+u) (t+v) (k+w) := by
  funext i
  rw [Pi.add_apply]
  unfold patch
  split_ifs <;> simp

theorem patch_sub (x y a b o : E) (s t k u v w : ℝ) :
    patch x y a b o s t k - patch x y a b o u v w =
      patch x y a b o (s-u) (t-v) (k-w) := by
  funext i
  rw [Pi.sub_apply]
  unfold patch
  split_ifs <;> simp

variable [Fintype E] (p : Pairs N) (q : Opposite N x y a b) (c : Crossing N o x y)

include p q c

/-- Among the five sites only x is a distinct neighbour of o.
A switched pair needs two distinct neighbours to contribute. -/
theorem outside_zero (s t k : ℝ) {d : E} (n : ¬ Touch N o d) :
    signal N (patch x y a b o s t k) o d = 0 := by
  obtain ⟨_,_,fa,fb⟩ := (crossing_iff q).mp c
  obtain ⟨i,j,r⟩ := p.partner n
  have g := p.reciprocal n r
  have miss {u : E} (l : Touch N o u) (v : Touch N u d) (e : u ≠ x) :
      patch x y a b o s t k u = 0 := by
    have uy : u ≠ y := fun h => c.2.1 (h ▸ l)
    have ua : u ≠ a := fun h => distance_two.mp fa (h ▸ l)
    have ub : u ≠ b := fun h => distance_two.mp fb (h ▸ l)
    have uo : u ≠ o := fun h => n (h ▸ v)
    simp only [patch,if_neg e,if_neg uy,if_neg ua,if_neg ub,if_neg uo]
  rw [g.signal_eq r.1]
  by_cases f : i = x
  · have jx : j ≠ x := fun h => r.1 (.inl (f.trans h.symm))
    rw [miss g.right.1 g.right.2 jx,mul_zero]
  rw [miss g.left.1 g.left.2 f,zero_mul]

theorem patch_value (s t k : ℝ) :
    returned N (patch x y a b o s t k) =
      ((((s+t)^4 + (s-t)^4 + 2*s^2*k^2 + k^4) : ℝ) : ℂ) := by
  let z := patch x y a b o s t k
  obtain ⟨r,_,u,v⟩ := (crossing_iff q).mp c
  have d := p.dual q
  have ox := (distance_one.mp r).1
  have oy : o ≠ y := fun e => c.2.1 (.inl e)
  have oa := distance_two.mp u
  have ob := distance_two.mp v
  have no : o ≠ a := fun e => oa (.inl e)
  have nb : o ≠ b := fun e => ob (.inl e)
  have xa : x ≠ a := fun e => q.1 (e.symm ▸ q.left.2)
  have xb : x ≠ b := fun e => q.1 (e.symm ▸ q.right.2)
  have ya : y ≠ a := fun e => q.1 (e.symm ▸ q.left.1)
  have yb : y ≠ b := fun e => q.1 (e.symm ▸ q.right.1)
  have xy : x ≠ y := fun e => q.1 (.inl e)
  have ab : a ≠ b := fun e => d.1 (.inl e)
  have zx : z x = s := by simp [z,patch]
  have zy : z y = s := by simp [z,patch,xy.symm]
  have za : z a = t := by simp [z,patch,xa.symm,ya.symm]
  have zb : z b = t := by simp [z,patch,xb.symm,yb.symm,ab.symm]
  have zo : z o = k := by simp [z,patch,ox,oy,no,nb]
  have five (f : E → ℂ) (support : ∀ i, z i = 0 → f i = 0) :
      ∑ i, f i = f x + (f y + (f a + (f b + f o))) := by
    trans ∑ i ∈ ({x,y,a,b,o} : Finset E), f i
    · symm
      apply sum_subset (subset_univ _)
      intro i _ h
      simp only [mem_insert,mem_singleton,not_or] at h
      apply support
      simp only [z,patch,if_neg h.1,if_neg h.2.1,if_neg h.2.2.1,
        if_neg h.2.2.2.1,if_neg h.2.2.2.2]
    rw [sum_insert (by simp [xy,xa,xb,ox.symm]),sum_insert (by simp [ya,yb,oy.symm]),
      sum_insert (by simp [ab,no.symm]),sum_pair nb.symm]
  let f := fun i j => signal N z i j * conj (z i * z j)
  have fi (i : E) (h : z i = 0) : ∑ j, f i j = 0 := by
    simp only [f,h,zero_mul,map_zero,mul_zero,sum_const_zero]
  have fj (i j : E) (h : z j = 0) : f i j = 0 := by simp only [f,h,mul_zero,map_zero]
  have near {i j : E} (l : Touch N i j) : signal N z i j = z i * z j := by
    rw [signal,Matrix.of_apply,if_pos l]
  have diag (i : E) : signal N z i i = z i * z i := near (.inl rfl)
  have far {i : E} (l : ¬ Touch N o i) : signal N z o i = 0 :=
    outside_zero p q c s t k l
  rw [returned_eq,Fintype.sum_prod_type]
  change ∑ i, ∑ j, f i j = _
  rw [five _ fi,five _ (fj x),five _ (fj y),five _ (fj a),five _ (fj b),five _ (fj o)]
  unfold f
  rw [Intrinsic.signal_swap p z o y,Intrinsic.signal_swap p z o a,Intrinsic.signal_swap p z o b]
  simp only [diag,near q.left.1,near q.left.1.flip,near q.left.2,near q.left.2.flip,
    near q.right.1,near q.right.1.flip,near q.right.2,near q.right.2.flip,
    near c.1,near c.1.flip,far c.2.1,far oa,far ob,
    q.signal_eq d.1,q.flip.signal_eq d.1,d.signal_eq q.1,d.flip.signal_eq q.1,
    zx,zy,za,zb,zo,map_mul,conj_ofReal,zero_mul,zero_add,add_zero,
    ofReal_add,ofReal_sub,ofReal_mul,ofReal_pow,ofReal_ofNat]
  ring

omit q c in
theorem uphill (bad : ¬ ∃ m, Binary.Responds N m) :
    ∃ z w, returned N z = 3172240 ∧ returned N (z+w) = 3171841 ∧
      returned N (z-w) = 3172041 := by
  have ne : Nonempty E := by
    by_contra e
    exact bad ⟨fun x _ => x,fun x => (e ⟨x⟩).elim,fun x => (e ⟨x⟩).elim,
      fun x => (e ⟨x⟩).elim⟩
  obtain ⟨o⟩ := ne
  have n := mt (centre_iff p o).mp bad
  push Not at n
  obtain ⟨x,i,j,l⟩ := n
  obtain ⟨y,g⟩ := p.second l.2.2.2.1 l.2.1.flip l.2.2.1
  have e := (crossing_iff_claw g l.2.2.2.1).mpr l
  obtain ⟨a,b,r⟩ := p.partner e.misses
  have eq := patch_value p (p.reciprocal e.misses r) e
  refine ⟨patch x y a b o 21 21 8,patch x y a b o 3 (-3) (-1),?_⟩
  rw [patch_add,patch_sub,eq,eq,eq]
  norm_num

#print axioms outside_zero
#print axioms patch_value
#print axioms uphill

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Mixture
