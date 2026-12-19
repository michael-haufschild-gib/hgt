import GaloisForLFunctions.HTGeometry.Distinctions.SmallestProbes

/-!
# The effect of one erasure on the extremal population

Every occupied history has exactly one other history
indistinguishable after the erasure. They have opposite
weights. Any reading separating this pair can replace
the erased coordinate in the whole detecting family.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws Observations

variable {I X R : Type*} [Fintype X] [AddCommGroup R]
  {F : I → Setoid X} {w : X → R} {A B : Set I} {o x y z v : X}
  {i j k : I} {D E : Set A} {C U : Set X}


theorem total_isolated (a : x ∈ C) (k : ∀ y ∈ occupied w, y ∈ C → x = y) :
    total w C = w x := by
  unfold total
  rw [Finset.sum_eq_single x,if_pos a]
  · intro y _ n
    by_cases p : y ∈ C
    · rw [if_pos p]
      exact by_contra fun t => n (k y t p).symm
    exact if_neg p
  exact fun t => (t (Finset.mem_univ x)).elim

theorem detects_one (k : ∀ y ∈ occupied w, y ∈ block F B x → x = y)
    (p : x ∈ occupied w) : Detects F w B :=
  ⟨x,fun t => p ((total_isolated (x := x) (w := w) (C := block F B x) (fun i _ => (F i).refl x) k).symm.trans t)⟩

theorem total_pair (a : x ∈ C) (b : y ∈ C) (n : x ≠ y)
    (k : ∀ z ∈ occupied w, z ∈ C → x = z ∨ y = z) :
    total w C = w x + w y := by
  have u : {x} ∪ (C \ {x}) = C := by
    ext t
    simp only [Set.mem_union,Set.mem_sdiff,Set.mem_singleton_iff]
    by_cases e : t = x
    · rw [e]
      exact iff_of_true (.inl rfl) a
    simp only [e,not_false_eq_true,and_true,false_or]
  rw [← u,total_union _ (Set.disjoint_left.mpr fun _ l r => r.2 l),
    total_isolated (show x ∈ ({x} : Set X) from rfl) (fun _ _ e => Eq.symm e)]
  exact congrArg (w x + ·) (total_isolated ⟨b,n.symm⟩
    (fun z m g => (k z m g.1).resolve_left (fun l => g.2 l.symm)))

def across (F : I → Setoid X) (w : X → R) (A : Set I) (i : I) (x y : X) :=
  x ∈ occupied w ∧ y ∈ occupied w ∧ y ∈ block F (A \ {i}) x ∧ x ≠ y

def substitute (A : Set I) (i k : I) := insert k (A \ {i})

namespace Tight

variable (t : Tight F w A)
include t

theorem neighbor (a : x ∈ occupied w) (u : A) :
    ∃! y, across F w A u.val x y := by
  obtain ⟨y,b,q,n⟩ := t.next a u
  refine ⟨y,⟨a,b,q,n⟩,?_⟩
  rintro z ⟨_,c,g,p⟩
  exact ((t.at_most_two a c b u g q).resolve_left p).resolve_right n

theorem opposite (u : A) (e : across F w A u.val x y) : w y = -w x := by
  have v : total w (block F (A \ {u.val}) x) = 0 :=
    by_contra fun l => (t.1.2 _ Set.sdiff_subset ⟨x,l⟩ u.property).2 rfl
  have h := total_pair (w := w) (x := x) (y := y) (C := block F (A \ {u.val}) x)
    (fun i _ => (F i).refl x) e.2.2.1 e.2.2.2
    (fun z m g => ((t.at_most_two e.1 e.2.1 m u e.2.2.1 g).resolve_left e.2.2.2).symm)
  rw [h,add_comm,add_eq_zero_iff_eq_neg] at v
  exact v

theorem substitute_at (u : A) (e : across F w A u.val x y) (n : ¬ F k x y) :
    Tight F w (substitute A u.val k) := by
  have f := t.1.finite
  apply t.change _ (f.sdiff.insert k)
  · have b := Set.ncard_insert_le k (A \ {u.val})
    have g : 0 < A.ncard := Set.ncard_pos f |>.mpr ⟨_,u.property⟩
    rw [Set.ncard_sdiff_singleton_of_mem u.property] at b
    omega
  apply detects_one _ e.1
  intro z c m
  rcases t.at_most_two e.1 e.2.1 c u e.2.2.1 (fun i l => m i (.inr l)) with p|p|p
  · exact (e.2.2.2 p).elim
  · exact (n (p.symm ▸ m k (.inl rfl))).elim
  exact p

end Tight


#print axioms total_isolated
#print axioms detects_one
#print axioms total_pair
#print axioms Tight.neighbor
#print axioms Tight.opposite
#print axioms Tight.substitute_at

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
