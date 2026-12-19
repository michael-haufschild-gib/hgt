import GaloisForLFunctions.HTGeometry.Distinctions.CostOfOneMorePopulation

/-!
# What connects two populations in a minimum joint record

Each population supplies all observable states. Matching the states by equality of profiles gives a unique equivalence preserving the order and the bit. Its coherence for any number of populations follows from equality.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

variable {N : Set (Set Y)} {a b : X → Y} {I J : Type*} {i j l : I} {r : Y → Set X}
  {g : Complete M} {d : Complete N} {e f : Equiv.Perm (Closed M)}
  {u v : X → Set X}

/-- Matching a second population to the first by equality in all contexts. -/
def Matches (g : Complete M) (N : Set (Set Y)) (a b : X → Y)
    (e : Equiv.Perm (Closed M)) :=
  ∀ S, profile N (b '' S) = profile N (a '' (e (close g S)).val)

theorem Matches.unique (h : Presents M N a) (t : Matches g N a b e)
    (l : Matches g N a b f) : e = f := by
  apply Equiv.ext
  intro R
  have q := (close_equal g).mpr (h.reflects _ _ ((t R.val).symm.trans (l R.val)))
  rwa [back,back,back] at q

theorem Presents.equiv (g : Complete M) (h : Presents M N a) (t : Exhausts N a) :
    ∃ u : Closed M ≃ Set.range (profile N), ∀ S,
      (u (close g S)).val = profile N (a '' S) := by
  let f : Closed M → Set.range (profile N) :=
    fun R => ⟨_,Set.mem_range_self (a '' R.val)⟩
  have l (S : Set X) : (f (close g S)).val = profile N (a '' S) := (h.equal t).mpr (g S)
  have i : Function.Injective f := by
    intro R W b
    have j := (close_equal g).mpr (h.reflects _ _ (congrArg Subtype.val b))
    rwa [back,back] at j
  have s : Function.Surjective f := by
    rintro ⟨_,U,rfl⟩
    obtain ⟨S,u⟩ := t U
    exact ⟨close g S,Subtype.ext ((l S).trans u)⟩
  exact ⟨Equiv.ofBijective _ ⟨i,s⟩,l⟩

theorem matched (g : Complete M) (h : Presents M N a) (t : Exhausts N a)
    (l : Presents M N b) (u : Exhausts N b) :
    ∃! e, Matches g N a b e := by
  obtain ⟨p,c⟩ := h.equiv g t
  obtain ⟨q,k⟩ := l.equiv g u
  have w : Matches g N a b (q.trans p.symm) := by
    intro S
    rw [← k,← c,back,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact ⟨_,w,fun _ r => Matches.unique h r w⟩

theorem Presents.comparison (h : Presents M N a) (t : Exhausts N a)
    (g : Complete M) : close g S ≤ close g T ↔
      profile N (a '' S ∪ a '' T) = profile N (a '' T) := by
  rw [absorbs,← Set.image_union,h.equal t]

theorem Matches.symmetry (h : Presents M N a) (t : Exhausts N a)
    (l : Presents M N b) (u : Exhausts N b) (w : Matches g N a b e) :
    Symmetry M e := by
  constructor
  · intro R W
    have q := combine (w R.val) (w W.val)
    rw [back,back] at q
    have r := w W.val
    rw [back] at r
    have z := h.comparison (S := (e R).val) (T := (e W).val) t g
    have s := l.comparison (S := R.val) (T := W.val) u g
    rw [back,back] at z s
    rw [z,s,q,r]
  intro R
  have q := same_mark (w R.val)
  rw [back,l,h] at q
  exact q.symm

theorem Matches.reverse (h : Presents M N a) (t : Exhausts N a)
    (w : Matches g N a b e) : Matches g N b a e.symm := by
  intro S
  rw [w,back,Equiv.apply_symm_apply]
  exact (h.equal t).mpr (g S).symm

theorem Matches.chain {c : X → Y} (w : Matches g N a b e)
    (z : Matches g N b c f) : Matches g N a c (f.trans e) := by
  intro S
  rw [z,w,back,Equiv.trans_apply]

theorem Matches.restrict {Z : Type*} {O : Set (Set Z)} {m : Z → Y} {a' b' : X → Z}
    (l : Presents O N m) (w : Matches g N (m ∘ a') (m ∘ b') e) :
    Matches g O a' b' e := by
  intro S
  apply l.reflects
  rw [← Set.image_comp,← Set.image_comp]
  exact w S

#print axioms Matches.unique
#print axioms Presents.equiv
#print axioms matched
#print axioms Presents.comparison
#print axioms Matches.symmetry
#print axioms Matches.reverse
#print axioms Matches.chain
#print axioms Matches.restrict

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
