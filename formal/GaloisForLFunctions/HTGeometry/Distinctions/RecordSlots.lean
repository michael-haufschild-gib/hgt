import GaloisForLFunctions.HTGeometry.Distinctions.RecordCapacity

/-!
# Reconstruction of the slots

Equality in the capacity bound forces a bijection between the original
slots and all two-element subsets of the internally defined places.
Any two places meet in exactly one slot.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Records

variable {E X : Type*} {C : Set (Set E)}

abbrev Slot (X : Type*) := {s : Set X // s.ncard = 2}

def duo {p q : X} (n : p ≠ q) : Slot X := ⟨{p,q},Set.ncard_pair n⟩

theorem duo_rev {p q : X} (n : p ≠ q) : duo n.symm = duo n :=
  Subtype.ext (Set.pair_comm _ _)

theorem duo_eq {p q r t : X} (i : p ≠ q) (j : r ≠ t) :
    duo i = duo j ↔ p = r ∧ q = t ∨ p = t ∧ q = r :=
  ⟨fun e => Set.pair_eq_pair_iff.mp (congrArg Subtype.val e),
    fun e => Subtype.ext (Set.pair_eq_pair_iff.mpr e)⟩

theorem slot_induction {P : Slot X → Prop} (h : ∀ (p q : X) (n : p ≠ q), P (duo n))
    (a : Slot X) : P a := by
  obtain ⟨p,q,n,e⟩ := Set.ncard_eq_two.mp a.property
  exact (show duo n = a from Subtype.ext e.symm) ▸ h p q n

theorem opposite {a : Slot X} {p : X} (u : p ∈ a.val) :
    ∃ q, q ≠ p ∧ a.val = {p,q} := by
  obtain ⟨x,y,k,e⟩ := Set.ncard_eq_two.mp a.property
  rw [e,Set.mem_insert_iff,Set.mem_singleton_iff] at u
  rcases u with rfl|rfl
  · exact ⟨_,k.symm,e⟩
  exact ⟨_,k,e.trans (Set.pair_comm _ _)⟩

theorem two_in {a : Slot X} {p q : X} (n : p ≠ q) (u : p ∈ a.val) (v : q ∈ a.val) :
    a.val = {p,q} := by
  obtain ⟨z,_,e⟩ := opposite (a := a) u
  rw [e,Set.mem_insert_iff,Set.mem_singleton_iff] at v
  rwa [v.resolve_left n.symm]

abbrev Except (p : X) := {q : X // q ≠ p}

theorem except_card [Finite X] (p : X) : Nat.card (Except p) = Nat.card X - 1 := by
  let S : Set X := {p}
  have eq : Nat.card ↥(Sᶜ : Set X) = Nat.card X - 1 := by
    rw [Nat.card_coe_set_eq,Set.ncard_compl,show S = {p} from rfl,Set.ncard_singleton]
  exact eq

namespace Saturated
variable [Finite E] (h : Saturated C) {p q : Place C} {x y : E}

/-- Each slot and either of its places determine the other place. -/
def address (x : E) : Slot (Place C) := ⟨incident C x,by
  rw [← Nat.card_coe_set_eq]; exact h.two x⟩

include h in
theorem other_exists {p : Place C} (u : x ∈ p.val) :
    ∃ q : Place C, q ≠ p ∧ incident C x = {p,q} :=
  opposite (a := h.address x) (p := p) u

def other (p : Place C) (t : p.val) : Except p :=
  ⟨(h.other_exists (p := p) t.property).choose,
    (h.other_exists (p := p) t.property).choose_spec.1⟩

theorem other_eq (p : Place C) (t : p.val) : incident C t.val = {p,(h.other p t).val} :=
  (h.other_exists (p := p) t.property).choose_spec.2

include h in
theorem incident_both (n : p ≠ q) (u : x ∈ p.val) (v : x ∈ q.val) :
    incident C x = {p,q} := two_in (a := h.address x) n u v

theorem other_bijective (p : Place C) : Function.Bijective (h.other p) := by
  rw [Nat.bijective_iff_injective_and_card,h.size,except_card]
  refine ⟨?_,rfl⟩
  intro a b e
  apply Subtype.ext
  apply h.1.separates
  rw [h.other_eq p a,h.other_eq p b,e]

include h in
theorem meet_unique (n : p ≠ q) (u : x ∈ p.val) (v : x ∈ q.val)
    (r : y ∈ p.val) (s : y ∈ q.val) : x = y :=
  h.1.separates ((h.incident_both n u v).trans (h.incident_both n r s).symm)

theorem address_bijective : Function.Bijective h.address := by
  refine ⟨fun _ _ e => h.1.separates (congrArg Subtype.val e),?_⟩
  intro a
  apply slot_induction _ a
  intro p q n
  obtain ⟨t,e⟩ := (h.other_bijective p).2 ⟨q,n.symm⟩
  exact ⟨t.val,Subtype.ext (show incident C t.val = {p,q} by rw [h.other_eq p t,e])⟩

def slots : E ≃ Slot (Place C) := Equiv.ofBijective _ h.address_bijective

theorem slots_eq (x : E) : (h.slots x).val = incident C x := rfl

def join (n : p ≠ q) : E := h.slots.symm (duo n)

theorem joined (n : p ≠ q) : incident C (h.join n) = {p,q} :=
  congrArg Subtype.val (h.slots.apply_symm_apply (duo n))

theorem joined_at (n : p ≠ q) (r : Place C) :
    h.join n ∈ r.val ↔ r = p ∨ r = q := by
  change r ∈ incident C (h.join n) ↔ _
  rw [h.joined n,Set.mem_insert_iff,Set.mem_singleton_iff]

theorem join_left (n : p ≠ q) : h.join n ∈ p.val := (h.joined_at n _).mpr (.inl rfl)

theorem join_right (n : p ≠ q) : h.join n ∈ q.val := (h.joined_at n _).mpr (.inr rfl)

theorem join_eq (n : p ≠ q) (u : x ∈ p.val) (v : x ∈ q.val) : h.join n = x :=
  h.meet_unique n (h.join_left n) (h.join_right n) u v

end Saturated

#print axioms Saturated.other_bijective
#print axioms Saturated.meet_unique
#print axioms Saturated.address_bijective
#print axioms Saturated.slots
#print axioms Saturated.joined_at

end Records

end GaloisForLFunctions.HTGeometry.Distinctions
