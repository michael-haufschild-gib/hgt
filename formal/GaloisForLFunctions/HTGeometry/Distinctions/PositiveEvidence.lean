import GaloisForLFunctions.HTGeometry.Distinctions.RecordRepresentation

/-!
# Recognition from positive evidence

A positive entry must be explainable from any free row by a different
free row whose visible evidence is present. Require the other free
rows to have incomparable traces. These conditions force the positions
to be all unordered pairs of free rows, with no count assumptions.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Records

variable {E : Type*} {C : Set (Set E)}

/-- No other free row is redundant as a positive explanation on p. -/
def Irredundant (p : Place C) : Prop :=
  ∀ q r : Place C, q ≠ p → r ≠ p → p.val ∩ q.val ⊆ r.val → q = r

/-- Every positive reading can be witnessed from inside the reference. -/
def Explains (p : Place C) : Prop :=
  ∀ a ∈ C, ∀ x ∈ a, ∃ q : Place C, q ≠ p ∧ x ∈ q.val ∧ p.val ∩ q.val ⊆ a

def Positive (C : Set (Set E)) : Prop :=
  Nonempty (Place C) ∧ (∀ x, ∃ a ∈ C, x ∈ a) ∧
    ∀ p : Place C, Irredundant p ∧ Explains p

namespace Positive
variable (h : Positive C) {p q r : Place C} {x y : E}
include h

theorem occupied (x : E) : ∃ p : Place C, x ∈ p.val := by
  obtain ⟨p⟩ := h.1
  obtain ⟨a,i,u⟩ := h.2.1 x
  obtain ⟨q,_,v,_⟩ := (h.2.2 p).2 a i x u
  exact ⟨q,v⟩

theorem second (i : x ∈ p.val) : ∃ q : Place C, q ≠ p ∧ x ∈ q.val := by
  obtain ⟨q,n,v,_⟩ := (h.2.2 p).2 _ p.property.1 x i
  exact ⟨q,n,v⟩

theorem many : Nontrivial (Place C) := by
  obtain ⟨p⟩ := h.1
  obtain ⟨x,u⟩ := p.property.2.1
  obtain ⟨q,n,_⟩ := h.second (p := p) u
  exact ⟨q,p,n⟩

theorem third : Third (Place C) := by
  intro p q
  by_contra w
  have b (x : E) : x ∈ p.val ∧ x ∈ q.val := by
    obtain ⟨r,i⟩ := h.occupied x
    obtain ⟨s,n,j⟩ := h.second (p := r) i
    have f (t : Place C) : t = p ∨ t = q :=
      or_iff_not_imp_left.mpr fun a => by_contra fun k => w ⟨t,a,k⟩
    rcases f r with rfl|rfl <;> rcases f s with k|k <;> subst_vars <;> tauto
  have e : p = q := Subtype.ext (Set.ext fun x => iff_of_true (b x).1 (b x).2)
  obtain ⟨x,u⟩ := p.property.2.1
  obtain ⟨r,n,_⟩ := h.second (p := p) u
  exact w ⟨r,n,fun k => n (k.trans e.symm)⟩

theorem common (n : p ≠ q) : ∃ x, x ∈ p.val ∧ x ∈ q.val := by
  by_contra g
  obtain ⟨r,i,j⟩ := h.third p q
  exact j ((h.2.2 p).1 q r n.symm i (fun x u => (g ⟨x,u⟩).elim)).symm

/-- Isolating one entry by free prescription determines every
other free row containing that entry. -/
theorem isolated (i : x ∈ p.val) :
    ∃ q : Place C, q ≠ p ∧ x ∈ q.val ∧ (∀ y ∈ p.val, y ∈ q.val → y = x) ∧
      ∀ r : Place C, r ≠ p → x ∈ r.val → q = r := by
  obtain ⟨a,w,t⟩ := isolate p.property i
  obtain ⟨q,n,v,b⟩ := (h.2.2 p).2 a w x ((t x i).mpr rfl)
  have u (y : E) (j : y ∈ p.val) (l : y ∈ q.val) : y = x :=
    (t y j).mp (b ⟨j,l⟩)
  exact ⟨q,n,v,u,fun r m k => (h.2.2 p).1 q r n m fun y d =>
    (u y d.1 d.2).symm ▸ k⟩

theorem meet_unique (n : p ≠ q) (i : x ∈ p.val) (j : x ∈ q.val)
    (u : y ∈ p.val) (v : y ∈ q.val) : x = y := by
  obtain ⟨r,_,_,d,l⟩ := h.isolated (p := p) i
  exact (d _ u ((l q n.symm j).symm ▸ v)).symm

theorem pair (n : p ≠ q) (i : x ∈ p.val) (j : x ∈ q.val) :
    incident C x = {p,q} := by
  obtain ⟨r,_,_,_,l⟩ := h.isolated (p := p) i
  ext t
  change x ∈ t.val ↔ t = p ∨ t = q
  constructor
  · intro z
    by_cases m : t = p
    · exact .inl m
    exact .inr ((l t m z).symm.trans (l q n.symm j))
  rintro (rfl|rfl)
  · exact i
  exact j

def address (x : E) : Slot (Place C) := ⟨incident C x,by
  obtain ⟨p,u⟩ := h.occupied x
  obtain ⟨q,n,v⟩ := h.second (p := p) u
  rw [h.pair n.symm u v,Set.ncard_pair n.symm]⟩

theorem bijective : Function.Bijective h.address := by
  constructor
  · intro x y e
    obtain ⟨p,u⟩ := h.occupied x
    obtain ⟨q,n,v⟩ := h.second (p := p) u
    have l := congrArg Subtype.val e
    exact h.meet_unique n.symm u v ((Set.ext_iff.mp l p).mp u) ((Set.ext_iff.mp l q).mp v)
  intro a
  apply slot_induction _ a
  intro p q n
  obtain ⟨x,i,j⟩ := h.common n
  exact ⟨x,Subtype.ext (h.pair n i j)⟩

def slots : E ≃ Slot (Place C) := Equiv.ofBijective _ h.bijective

theorem star (p : Place C) : node h.slots p = p.val := rfl

theorem joined (n : p ≠ q) (r : Place C) :
    link h.slots n ∈ r.val ↔ r = p ∨ r = q := link_node h.slots n r

theorem left (n : p ≠ q) : link h.slots n ∈ p.val := (h.joined n p).mpr (.inl rfl)

theorem right (n : p ≠ q) : link h.slots n ∈ q.val := (h.joined n q).mpr (.inr rfl)

end Positive

#print axioms Positive.third
#print axioms Positive.common
#print axioms Positive.isolated
#print axioms Positive.pair
#print axioms Positive.bijective
#print axioms Positive.slots

end Records

end GaloisForLFunctions.HTGeometry.Distinctions
