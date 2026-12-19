import GaloisForLFunctions.HTGeometry.Distinctions.Explanations

/-!
# Minimal supports beyond a single change

A nonempty possible set larger than an elementary support contains
three distinct answers or two copies each of two different answers.
These obstructions have no proper subconfiguration of either kind.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

variable {X Y : Type*} {f : X → Y} {s t : Set X} {x y z w : X}

theorem Triangle.possible (h : Triangle f s) : Possible f s := by
  obtain ⟨a,b,c,i,j,k,rfl⟩ := h
  have ab : a ≠ b := fun e => i (congrArg f e)
  have ac : a ≠ c := fun e => j (congrArg f e)
  have bc : b ≠ c := fun e => k (congrArg f e)
  refine ⟨(Equiv.swap b c).trans (Equiv.swap a b),fun x u => ?_,fun x u => ?_⟩
  · change f (Equiv.swap a b (Equiv.swap b c x)) ≠ f x
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at u
    rcases u with rfl|rfl|rfl
    · rw [Equiv.swap_apply_of_ne_of_ne ab ac,Equiv.swap_apply_left]
      exact i.symm
    · rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne ac.symm bc.symm]
      exact k.symm
    rw [Equiv.swap_apply_right,Equiv.swap_apply_right]
    exact j
  change Equiv.swap a b (Equiv.swap b c x) = x
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at u
  rw [Equiv.swap_apply_of_ne_of_ne u.2.1 u.2.2,Equiv.swap_apply_of_ne_of_ne u.1 u.2.1]

theorem Square.possible (h : Square f s) : Possible f s := by
  obtain ⟨x,y,z,w,u,v,i,p,q,rfl⟩ := h
  have j : f y ≠ f w := fun e => i (u.trans (e.trans v.symm))
  have xw : x ≠ w := fun e => i ((congrArg f e).trans v.symm)
  have zy : z ≠ y := fun e => i (u.trans (congrArg f e.symm))
  refine ⟨(Equiv.swap y w).trans (Equiv.swap x z),fun a t => ?_,fun a t => ?_⟩
  · change f (Equiv.swap x z (Equiv.swap y w a)) ≠ f a
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at t
    rcases t with rfl|rfl|rfl|rfl
    · rw [Equiv.swap_apply_of_ne_of_ne p xw,Equiv.swap_apply_left]
      exact i.symm
    · rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne xw.symm q.symm]
      exact j.symm
    · rw [Equiv.swap_apply_of_ne_of_ne zy q,Equiv.swap_apply_right]
      exact i
    rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne p.symm zy.symm]
    exact j
  change Equiv.swap x z (Equiv.swap y w a) = a
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at t
  rw [Equiv.swap_apply_of_ne_of_ne t.2.1 t.2.2.2,Equiv.swap_apply_of_ne_of_ne t.1 t.2.2.1]

private theorem doubled (h : Possible f s) (p : x ∈ s) (q : y ∈ s) (ne : x ≠ y)
    (eq : f x = f y) :
    ∃ t ⊆ s, Triangle f t ∨ Square f t := by
  obtain ⟨e,r⟩ := h
  have a := (r.1 _ p).symm
  have b : f x ≠ f (e y) := fun k => r.1 _ q (k.symm.trans eq)
  have u := r.stays p
  have v := r.stays q
  by_cases w : f (e x) = f (e y)
  · exact ⟨{x,y,e x,e y},Set.insert_subset p (Set.insert_subset q
      (Set.pair_subset_iff.mpr ⟨u,v⟩)),.inr ⟨x,y,e x,e y,eq,w,a,ne,e.injective.ne ne,rfl⟩⟩
  exact ⟨{x,e x,e y},Set.insert_subset p (Set.pair_subset_iff.mpr ⟨u,v⟩),
    .inl ⟨x,e x,e y,a,b,w,rfl⟩⟩

theorem Possible.contains_shape (h : Possible f s) (p : s.Nonempty) (k : ¬ Elementary f s) :
    ∃ t ⊆ s, Triangle f t ∨ Square f t := by
  obtain ⟨a,u⟩ := p
  obtain ⟨b,v,n⟩ := h.crossing u
  have r : ¬ s ⊆ {a,b} := fun l =>
    k (elementary_iff.mpr ⟨a,b,n,Set.Subset.antisymm l (Set.pair_subset_iff.mpr ⟨u,v⟩)⟩)
  obtain ⟨c,w,d⟩ := Set.not_subset.mp r
  by_cases e : f a = f c
  · exact doubled h u w (fun q => d (.inl q.symm)) e
  by_cases g : f b = f c
  · exact doubled h v w (fun q => d (.inr q.symm)) g
  exact ⟨{a,b,c},Set.insert_subset u (Set.pair_subset_iff.mpr ⟨v,w⟩),
    .inl ⟨a,b,c,n,e,g,rfl⟩⟩

theorem shape_minimal (h : Triangle f s ∨ Square f s) (l : t ⊆ s)
    (p : Possible f t) (u : t.Nonempty) (k : ¬ Elementary f t) : t = s := by
  obtain ⟨v,b,w⟩ := p.contains_shape u k
  have sm := b.trans l
  suffices v = s from Set.Subset.antisymm l (this ▸ b)
  rcases h with h|h
  · apply Set.eq_of_subset_of_ncard_le sm _ h.size.1
    rw [h.size.2]
    rcases w with r|r
    · exact le_of_eq r.size.2.symm
    rw [r.size.2]
    decide
  have z := w.resolve_left (h.no_triangle sm)
  exact Set.eq_of_subset_of_ncard_le sm (le_of_eq (h.size.2.trans z.size.2.symm)) h.size.1

#print axioms Triangle.possible
#print axioms Square.possible
#print axioms Possible.contains_shape
#print axioms shape_minimal

end GaloisForLFunctions.HTGeometry.Distinctions
