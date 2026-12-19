import GaloisForLFunctions.HTGeometry.Distinctions.ComparisonSupport

/-!
# The sharp threshold for losing geometry

A transvection of the group of questions changes a comparison on
two places into parity on four places. This involutive group
automorphism cannot be extended to the order. Four places are
necessary and sufficient for this obstruction.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

namespace Bit

open Maps
variable {X : Type*}

def shear (a b : X) (v : Bit X) (p : Bit X) := if p.obs a b then p else p + v

theorem shear_add (a b : X) (v p q : Bit X) :
    shear a b v (p + q) = shear a b v p + shear a b v q := by
  simp only [shear,add_at]
  by_cases i : p.obs a b <;> by_cases j : q.obs a b
  · rw [if_pos (iff_of_true i j),if_pos i,if_pos j]
  · rw [if_neg (fun h => j (h.mp i)),if_pos i,if_neg j,add_assoc]
  · rw [if_neg (fun h => i (h.mpr j)),if_neg i,if_pos j,add_right_comm p q v]
  rw [if_pos (iff_of_false i j),if_neg i,if_neg j,add_add_add_comm p v q v,twice,add_zero]

theorem shear_twice {a b : X} {v : Bit X} (i : v.obs a b) :
    Function.Involutive (shear a b v) := by
  intro p
  by_cases k : p.obs a b
  · rw [shear,if_pos (show (shear a b v p).obs a b by rw [shear,if_pos k]; exact k),
      shear,if_pos k]
  rw [shear,show shear a b v p = p + v from if_neg k,add_at,
    if_neg (fun h => k (h.mpr i)),add_assoc,twice,add_zero]

def transvection {a b : X} {v : Bit X} (i : v.obs a b) : Bit X ≃+ Bit X :=
  ⟨Function.Involutive.toPerm _ (shear_twice i),shear_add a b v⟩

theorem shear_at {v : Bit X} {a b c d : X} (n : ¬v.obs c d) (p : Bit X) :
    (shear a b v p).obs c d ↔ (p.obs c d ↔ p.obs a b) := by
  rw [shear]
  by_cases t : p.obs a b
  · rw [if_pos t]; tauto
  rw [if_neg t,add_at]; tauto

theorem four {a b c d : X} (i : a ≠ b) (j : a ≠ c) (k : a ≠ d)
    (l : b ≠ c) (m : b ≠ d) (n : c ≠ d) :
    ∃ T : Bit X ≃+ Bit X, Function.Involutive T ∧ ¬Geometric T.toAddMonoidHom := by
  have v : (cut {c}).obs a b := (asks _ _ _).mpr (iff_of_false j l)
  let f := transvection v
  refine ⟨f,shear_twice v,fun g => ?_⟩
  have s : support f.toAddMonoidHom c d = {a,b,c,d} := by
    ext x
    rw [support_at]
    change (¬(shear a b (cut {c}) (cut {x})).obs c d) ↔ _
    have q (y z w : X) : (cut {w}).obs y z ↔ (y = w ↔ z = w) := asks _ _ _
    have z : ¬(cut {c}).obs c d := fun h => n.symm ((q _ _ _).mp h |>.mp rfl)
    rw [shear_at z,q,q]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,eq_comm (a := x)]
    by_cases t : a = x
    · subst x; simp [i.symm,j.symm,k.symm]
    by_cases u : b = x
    · subst x; simp [t,l.symm,m.symm]
    by_cases w : c = x
    · subst x; simp [n.symm,t,u]
    tauto
  have t := (g.short c d).bound
  rw [s,Set.ncard_eq_four.mpr ⟨_,_,_,_,i,j,k,l,m,n,rfl⟩] at t
  exact (by decide : ¬ 4 ≤ 2) t

theorem automorphism_threshold :
    (∀ T : Bit X ≃+ Bit X, ∃! F, Extends T.toAddMonoidHom F) ↔
      Finite X ∧ Nat.card X ≤ 3 := by
  refine ⟨fun h => ?_,by rintro ⟨_,m⟩ T; exact all_three m _⟩
  have no (S : Set X) (i : S.ncard = 4) : False := by
    obtain ⟨_,_,_,_,a,b,c,d,e,f,_⟩ := Set.ncard_eq_four.mp i
    obtain ⟨T,_,k⟩ := four a b c d e f
    exact k (extension_iff.mp (h T))
  have f : (Set.univ : Set X).Finite := by
    by_contra k
    obtain ⟨S,_,_,i⟩ := Set.Infinite.exists_subset_ncard_eq k 4
    exact no S i
  haveI : Finite X := Set.finite_univ_iff.mp f
  refine ⟨this,?_⟩
  by_contra g
  have q : 4 ≤ (Set.univ : Set X).ncard := by rw [Set.ncard_univ]; omega
  obtain ⟨S,_,i⟩ := Set.exists_subset_card_eq q
  exact no S i

#print axioms shear_add
#print axioms shear_twice
#print axioms transvection
#print axioms four
#print axioms automorphism_threshold

end Bit

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
