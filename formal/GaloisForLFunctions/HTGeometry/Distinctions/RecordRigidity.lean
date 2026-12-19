import GaloisForLFunctions.HTGeometry.Distinctions.CutRecords

/-!
# Rigidity at minimum propagation

One free row with least reach forces all records to be cuts of the
recovered places. The converse follows from a local parity identity.
Equivalently, it suffices for one row to see translations by all others.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Records

variable {E X : Type*} {C : Set (Set E)}

/-- In a cut table, agreement on a star except at one position
forces agreement everywhere away from the opposite star. -/
theorem determined_off (e : E ≃ Slot X) {p q : X} {d : E}
    (m : p ≠ q) (v : d ∈ node e q) {a b : Set E} (i : a ∈ cuts e) (j : b ∈ cuts e)
    (k : ∀ y ∈ node e p, y ≠ d → (y ∈ a ↔ y ∈ b)) : toggle a b ⊆ node e q := by
  have t := closed e i j
  have r : side e p (toggle a b) ⊆ {q} := by
    rintro s ⟨n,w⟩
    have c : link e n = d := by
      by_contra f
      exact w (k _ ((link_node e n _).mpr (.inl rfl)) f)
    have o := (link_node e n q).mp (c.symm ▸ v)
    exact (o.resolve_left m.symm).symm
  rw [← front_side e p t]
  rintro x ⟨⟨s,h,g⟩,_⟩
  have m : s = q := r g
  exact (show q ∈ (e x).val from m ▸ h)

namespace Saturated

variable [Finite E] (h : Saturated C) {p : Place C}

theorem star (p : Place C) : node h.slots p = p.val := rfl

/-- Enough translations to generate all cuts using one reference. -/
def Translates (p : Place C) : Prop :=
  ∀ q : Place C, p ≠ q → ∀ a ∈ C, toggle a q.val ∈ C

theorem generates (z : ∅ ∈ C) (t : Translates p) {S : Set (Place C)} (o : p ∉ S) :
    front h.slots S ∈ C := by
  have sf := Set.toFinite S
  induction S, sf using Set.Finite.induction_on with
  | empty => rwa [front_empty]
  | @insert q S n _ ih =>
    have l : p ≠ q := fun e => o (Set.mem_insert_iff.mpr (Or.inl e))
    have k : p ∉ S := fun u => o (Set.mem_insert_of_mem _ u)
    rw [front_insert h.slots n,h.star]
    exact t q l _ (ih k)

theorem rigid_of_translates (z : ∅ ∈ C) (t : Translates p) : C = cuts h.slots := by
  have all (S : Set (Place C)) : front h.slots S ∈ C := by
    by_cases k : p ∈ S
    · rw [← front_compl h.slots S]; exact h.generates z t (fun u => u k)
    exact h.generates z t k
  apply Set.Subset.antisymm
  · intro a u
    exact ⟨_,h.determines p (all (side h.slots p a)) u (fits h.slots p a)⟩
  rintro a ⟨S,rfl⟩
  exact all S

theorem rigid (z : ∅ ∈ C) (l : Least p) : C = cuts h.slots :=
  h.rigid_of_translates (p := p) z (fun _ n _ i => h.translated z l n i)

theorem least_of_cuts (s : C = cuts h.slots) (p : Place C) : Least p := by
  intro d u
  obtain ⟨q,n,w⟩ := h.other_exists (p := p) u
  have v : q ∈ incident C d := by rw [w]; exact Set.mem_insert_of_mem _ rfl
  rw [← h.size q,Nat.card_coe_set_eq]
  refine Set.ncard_le_ncard ?_
  rintro x ⟨a,i,b,j,k,f⟩
  have i' : a ∈ cuts h.slots := s ▸ i
  have j' : b ∈ cuts h.slots := s ▸ j
  exact determined_off h.slots (p := p) (q := q) (d := d) n.symm v i' j' k (show x ∈ toggle a b from f)

theorem algebra (p : Place C) :
    C = cuts h.slots ↔ ∀ a ∈ C, ∀ b ∈ C, toggle a b ∈ C := by
  constructor
  · intro s a i b j
    exact s.symm ▸ closed h.slots (a := a) (b := b) (s ▸ i) (s ▸ j)
  intro k
  have z := k _ p.property.1 _ p.property.1
  rw [show toggle p.val p.val = ∅ from by ext x; simp [mem_toggle]] at z
  exact h.rigid_of_translates (p := p) z (fun q _ a i => k a i _ q.property.1)

theorem least_iff (z : ∅ ∈ C) (p : Place C) : Least p ↔ C = cuts h.slots :=
  ⟨h.rigid z,fun s => h.least_of_cuts s p⟩

end Saturated

#print axioms determined_off
#print axioms Saturated.rigid_of_translates
#print axioms Saturated.rigid
#print axioms Saturated.least_of_cuts
#print axioms Saturated.algebra
#print axioms Saturated.least_iff

end Records

end GaloisForLFunctions.HTGeometry.Distinctions
