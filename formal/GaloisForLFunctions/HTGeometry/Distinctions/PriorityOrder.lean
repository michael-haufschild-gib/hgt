import GaloisForLFunctions.HTGeometry.Distinctions.TwoStateProbes

/-!
# The order of first occurrence

The earlier sets determine a unique list without repetitions.
Appending letters already used does not affect this order,
and appending a new letter adds it at the end.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Synthesis

universe u

variable {I X Y : Type u} {F : I → X → X} {G : I → Y → Y}
  {f g : X → X} {q : X → Y} {x : X} {v w : List I} {i j : I}
variable {P : Scope I} {T : Rule P}

def SameOrder (w v : List I) := letters w = letters v ∧ earlier w = earlier v

theorem earlier_missing (a : i ∉ letters w) : earlier w i = letters w := by
  rw [earlier,prior_absent a]

theorem signs_missing (a : i ∉ letters w) : signs w i = parity w := by
  rw [signs,prior_absent a]

theorem prior_old (v : List I) (a : i ∈ letters w) : prior i (w ++ v) = prior i w := by
  rw [prior_join,if_pos (show i ∈ w from a)]

theorem earlier_old (v : List I) (a : i ∈ letters w) : earlier (w ++ v) i = earlier w i :=
  congrArg letters (prior_old v a)

theorem signs_old (v : List I) (a : i ∈ letters w) : signs (w ++ v) i = signs w i :=
  congrArg parity (prior_old v a)

theorem prior_new (a : i ∉ letters w) : prior i (w ++ [i]) = w := by
  rw [prior_join,if_neg (show i ∉ w from a),prior,if_pos rfl,List.append_nil]

theorem earlier_new (a : i ∉ letters w) : earlier (w ++ [i]) i = letters w :=
  congrArg letters (prior_new a)

theorem signs_new (a : i ∉ letters w) : signs (w ++ [i]) i = parity w :=
  congrArg parity (prior_new a)

theorem earlier_join (i : I) (w v : List I) : earlier (w ++ v) i =
    if i ∈ letters w then earlier w i else letters w ∪ earlier v i := by
  by_cases t : i ∈ letters w
  · rw [if_pos t,earlier_old v t]
  rw [if_neg t,earlier,prior_join,if_neg (show i ∉ w from t),letters_join]
  rfl

theorem SameOrder.append (t : SameOrder w v) (z : List I) : SameOrder (w ++ z) (v ++ z) := by
  constructor
  · rw [letters_join,letters_join,t.1]
  funext i
  rw [earlier_join,earlier_join,t.1,t.2]

theorem repeat_order (s : letters v ⊆ letters w) : SameOrder (w ++ v) w := by
  have e : letters (w ++ v) = letters w := (letters_join _ _).trans (Set.union_eq_self_of_subset_right s)
  refine ⟨e,funext fun i => ?_⟩
  by_cases a : i ∈ letters w
  · exact earlier_old v a
  rw [earlier_missing (fun t => a (e.le t)),earlier_missing a,e]

theorem sameOrder_of_list (w : List I) : ∃ v, v.Nodup ∧ SameOrder w v := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[],List.nodup_nil,rfl,rfl⟩
  | append_singleton w i ih =>
    obtain ⟨v,a,t⟩ := ih
    by_cases p : i ∈ letters w
    · have h := repeat_order (w := w) (v := [i]) (by rw [letters_single]; exact Set.singleton_subset_iff.mpr p)
      exact ⟨v,a,h.1.trans t.1,h.2.trans t.2⟩
    have n : i ∉ v := fun e => p (t.1.ge e)
    exact ⟨v ++ [i],List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨n,a⟩),t.append _⟩

theorem earlier_cons (e : j ≠ i) (w : List I) :
    earlier (j :: w) i = insert j (earlier w i) := by
  rw [earlier,prior,if_neg e,letters_cons]
  rfl

theorem first_iff : earlier (i :: w) j = ∅ ↔ i = j := by
  constructor
  · intro u
    by_contra n
    rw [earlier_cons n] at u
    exact Set.notMem_empty i (u.le (Or.inl rfl))
  rintro rfl
  rw [earlier,prior,if_pos rfl,letters_nil]

theorem order_unique (a : w.Nodup) (b : v.Nodup) (t : SameOrder w v) : w = v := by
  induction w generalizing v with
  | nil =>
    exact (List.eq_nil_iff_forall_not_mem.mpr fun i m =>
      (List.mem_nil_iff i).mp (t.1.ge m)).symm
  | cons i w h =>
    obtain ⟨j,v,rfl⟩ := List.exists_cons_of_ne_nil (l := v) (by
      intro n
      have u := t.1.le (List.mem_cons.mpr (Or.inl (rfl : i = i)))
      rw [n,letters_nil] at u
      exact u.elim)
    have l := (first_iff (w := w) (i := i)).mpr rfl
    rw [t.2] at l
    have z : j = i := first_iff.mp l
    subst i
    have m := List.nodup_cons.mp a
    have n := List.nodup_cons.mp b
    have cancel {A B : Set I} (p : j ∉ A) (q : j ∉ B) (u : insert j A = insert j B) :
        A = B := by
      ext i
      by_cases g : i = j
      · exact iff_of_false (g.symm ▸ p) (g.symm ▸ q)
      simpa only [Set.mem_insert_iff,or_iff_right g] using (Set.ext_iff.mp u i)
    have e : letters w = letters v := cancel m.1 n.1 (by rw [← letters_cons,← letters_cons,t.1])
    refine congrArg (List.cons _) (h m.2 n.2 ⟨e,funext fun k => ?_⟩)
    by_cases p : j = k
    · subst k; rw [earlier_missing m.1,earlier_missing n.1,e]
    have y := congrFun t.2 k
    rw [earlier_cons p,earlier_cons p] at y
    exact cancel (fun l => m.1 (earlier_below _ _ l)) (fun l => n.1 (earlier_below _ _ l)) y

#print axioms earlier_join
#print axioms repeat_order
#print axioms sameOrder_of_list
#print axioms first_iff
#print axioms order_unique

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
