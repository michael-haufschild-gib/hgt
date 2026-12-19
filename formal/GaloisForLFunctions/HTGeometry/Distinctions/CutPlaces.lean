import GaloisForLFunctions.HTGeometry.Distinctions.CutRecords

/-!
# Intrinsic recognition of the places of a cut family

All patterns can be prescribed on the positions meeting one place.
A nontrivial split with at least two places on each side contains four
positions around a rectangle. No cut selects a single corner of it.
Thus the free records are precisely the nonempty stars.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Records

variable {E X : Type*} (e : E ≃ Slot X)

theorem prescribe (p : X) : Function.Surjective (trace (C := cuts e) (node e p)) := by
  intro T
  let a := {x : E | ∃ h : x ∈ node e p, (⟨x,h⟩ : node e p) ∈ T}
  refine ⟨⟨front e (side e p a),_,rfl⟩,?_⟩
  ext x
  change x.val ∈ front e (side e p a) ↔ x ∈ T
  rw [fits e p a _ x.property]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨x.property,h⟩⟩

theorem unique (p : X) : Function.Injective (trace (C := cuts e) (node e p)) := by
  intro a b l
  have u : side e p a.val = side e p b.val := by
    ext q
    by_cases n : p = q
    · subst q
      exact iff_of_false (off e p _) (off e p _)
    rw [mem_side e n,mem_side e n]
    exact Set.ext_iff.mp l ⟨link e n,(link_node e n p).mpr (Or.inl rfl)⟩
  exact Subtype.ext ((front_side e p a.property).symm.trans
    ((congrArg (front e) u).trans (front_side e p b.property)))

theorem node_nonempty [Nontrivial X] (p : X) : (node e p).Nonempty := by
  obtain ⟨q,n⟩ := exists_ne p
  exact ⟨_,(link_node e n.symm p).mpr (.inl rfl)⟩

theorem node_free [Nontrivial X] (p : X) : Free (cuts e) (node e p) :=
  ⟨node_mem e p,node_nonempty e p,prescribe e p⟩

theorem isolate {C : Set (Set E)} {r : Set E} (h : Free C r) {x : E} (_u : x ∈ r) :
    ∃ a ∈ C, ∀ y ∈ r, y ∈ a ↔ y = x := by
  obtain ⟨a,k⟩ := h.2.2 {t | t.val = x}
  exact ⟨a.val,a.property,fun y w => Set.ext_iff.mp k ⟨y,w⟩⟩

theorem disagrees {S : Set X} {p q : X} (h : p ∈ S) (k : q ∈ Sᶜ) : p ≠ q :=
  fun a => k (a ▸ h)

theorem crosses {S : Set X} {p q : X} (h : p ∈ S) (k : q ∈ Sᶜ) :
    link e (disagrees h k) ∈ front e S := (link_front e _ _).mpr fun t => k (t.mp h)

theorem sparse_side {S : Set X} (g : Free (cuts e) (front e S)) :
    S.Subsingleton ∨ Sᶜ.Subsingleton := by
  by_contra z
  obtain ⟨p,h,r,i,m⟩ := (not_not.mp (Set.not_nontrivial_iff.not.mpr
    (fun k => z (.inl k))))
  obtain ⟨q,j,s,l,n⟩ := (not_not.mp (Set.not_nontrivial_iff.not.mpr
    (fun k => z (.inr k))))
  obtain ⟨a,⟨T,rfl⟩,u⟩ := isolate g (crosses e h j)
  have yes := (link_front e _ T).mp ((u _ (crosses e h j)).mpr rfl)
  have no {x y : X} (a : x ∈ S) (b : y ∈ Sᶜ) (d : x ≠ p ∨ y ≠ q) : x ∈ T ↔ y ∈ T := by
    by_contra f
    have t := (u _ (crosses e a b)).mp ((link_front e _ T).mpr f)
    rcases (link_eq e _ _).mp t with ⟨rfl,rfl⟩|⟨w,_⟩
    · exact d.elim (fun g => g rfl) (fun g => g rfl)
    exact disagrees a j w
  exact yes ((no h l (.inr n.symm)).trans
    ((no i l (.inl m.symm)).symm.trans (no i j (.inl m.symm))))

theorem free_is_node {a : Set E} (g : Free (cuts e) a) : ∃ p, node e p = a := by
  obtain ⟨S,rfl⟩ := g.1
  obtain ⟨x,⟨p,_,h⟩,q,_,i⟩ := g.2.1
  rcases sparse_side e g with u|v
  · have w : S = {p} := Set.ext fun t => ⟨fun j => u j h,fun j =>
      (show t = p from j).symm ▸ h⟩
    rw [w,front_singleton]; exact ⟨p,rfl⟩
  have w : Sᶜ = {q} := Set.ext fun t => ⟨fun j => v j i,fun j =>
    (show t = q from j).symm ▸ i⟩
  rw [← front_compl e S,w,front_singleton]; exact ⟨q,rfl⟩

theorem free_iff [Nontrivial X] {a : Set E} : Free (cuts e) a ↔ ∃ p, node e p = a := by
  refine ⟨free_is_node e,?_⟩
  rintro ⟨p,rfl⟩
  exact node_free e p

/-- Without any finiteness condition, three places suffice to identify
each separate place as a record. -/
def Third (X : Type*) := ∀ p q : X, ∃ r, r ≠ p ∧ r ≠ q

theorem node_injective (m : Third X) : Function.Injective (node e) := by
  intro p q h
  obtain ⟨r,l,k⟩ := m p q
  have a := (link_node e l.symm p).mpr (Or.inl rfl)
  rw [h,link_node] at a
  exact (a.resolve_right k.symm).symm

def places [Nontrivial X] (m : Third X) : X ≃ Place (cuts e) :=
  Equiv.ofBijective (fun p => ⟨node e p,node_free e p⟩)
    ⟨fun _ _ t => node_injective e m (congrArg Subtype.val t),by
      intro a
      obtain ⟨p,k⟩ := free_is_node e a.property
      exact ⟨p,Subtype.ext k⟩⟩

theorem places_val [Nontrivial X] (m : Third X) (p : X) : (places e m p).val = node e p := rfl

#print axioms prescribe
#print axioms unique
#print axioms sparse_side
#print axioms free_iff
#print axioms node_injective
#print axioms places

end Records

end GaloisForLFunctions.HTGeometry.Distinctions
