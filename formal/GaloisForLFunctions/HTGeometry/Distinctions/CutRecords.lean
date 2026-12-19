import GaloisForLFunctions.HTGeometry.Distinctions.RecordReach

/-!
# The family of cuts of a set

A cut lists the two-element subsets separated by a unary question.
The question is recoverable up to taking its complement. The records
are closed under pointwise disagreement.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Records

variable {E X : Type*}

def split (S : Set X) (d : Slot X) : Prop :=
  (∃ p ∈ d.val, p ∈ S) ∧ ∃ p ∈ d.val, p ∉ S

theorem split_duo (S : Set X) {p q : X} (n : p ≠ q) :
    split S (duo n) ↔ ¬(p ∈ S ↔ q ∈ S) := by
  simp only [split,duo,Set.exists_mem_insert,Set.mem_singleton_iff,exists_eq_left]
  tauto

variable (e : E ≃ Slot X)

def front (S : Set X) : Set E := {x | split S (e x)}

def cuts := Set.range (front e)

def node (p : X) : Set E := {x | p ∈ (e x).val}

def link {p q : X} (n : p ≠ q) : E := e.symm (duo n)

theorem link_rev {p q : X} (n : p ≠ q) : link e n.symm = link e n := by
  rw [link,link,duo_rev n]

theorem link_eq {p q r s : X} (i : p ≠ q) (j : r ≠ s) :
    link e i = link e j ↔ p = r ∧ q = s ∨ p = s ∧ q = r := by
  rw [link,link,e.symm.injective.eq_iff,duo_eq]

theorem link_node {p q : X} (n : p ≠ q) (r : X) :
    link e n ∈ node e r ↔ r = p ∨ r = q := by
  change r ∈ (e (e.symm (duo n))).val ↔ _
  rw [e.apply_symm_apply]
  exact Set.mem_insert_iff

theorem link_front {p q : X} (n : p ≠ q) (S : Set X) :
    link e n ∈ front e S ↔ ¬(p ∈ S ↔ q ∈ S) := by
  change split S (e (e.symm (duo n))) ↔ _
  rw [e.apply_symm_apply,split_duo]

theorem every_link {P : E → Prop} (h : ∀ (p q : X) (n : p ≠ q), P (link e n)) (x : E) : P x := by
  rw [← e.symm_apply_apply x]
  exact slot_induction (P := fun t => P (e.symm t)) h (e x)

theorem link_from {x : E} {p : X} (u : x ∈ node e p) :
    ∃ q, ∃ n : p ≠ q, link e n = x := by
  obtain ⟨q,n,t⟩ := opposite (a := e x) (p := p) u
  exact ⟨q,n.symm,e.symm_apply_eq.mpr (Subtype.ext t.symm)⟩

theorem front_empty : front e ∅ = ∅ := by
  ext x
  apply every_link e _ x
  intro p q n
  rw [link_front]
  simp

theorem front_compl (S : Set X) : front e Sᶜ = front e S := by
  ext x
  apply every_link e _ x
  intro p q n
  rw [link_front,link_front,Set.mem_compl_iff,Set.mem_compl_iff]
  tauto

theorem front_singleton (p : X) : front e {p} = node e p := by
  ext x
  apply every_link e _ x
  intro r s n
  simp only [link_front,link_node,Set.mem_singleton_iff]
  constructor
  · intro k
    by_cases i : p = r
    · exact Or.inl i
    exact Or.inr (by_contra fun j => k (iff_of_false (Ne.symm i) (Ne.symm j)))
  rintro (rfl|rfl) u
  · exact n (u.mp rfl).symm
  exact n (u.mpr rfl)

theorem front_toggle (S T : Set X) :
    front e (toggle S T) = toggle (front e S) (front e T) := by
  ext x
  apply every_link e _ x
  intro r s n
  simp only [mem_toggle,link_front]
  tauto

theorem front_insert {p : X} {S : Set X} (h : p ∉ S) :
    front e (insert p S) = toggle (front e S) (node e p) := by
  have w : insert p S = toggle S {p} := by
    ext t
    simp only [mem_toggle,Set.mem_insert_iff,Set.mem_singleton_iff]
    by_cases k : t = p
    · subst t; tauto
    tauto
  rw [w,front_toggle,front_singleton]

theorem blank : ∅ ∈ cuts e := ⟨_,front_empty e⟩

theorem node_mem (p : X) : node e p ∈ cuts e := ⟨_,front_singleton e p⟩

theorem closed {a b : Set E} (i : a ∈ cuts e) (j : b ∈ cuts e) :
    toggle a b ∈ cuts e := by
  obtain ⟨S,rfl⟩ := i
  obtain ⟨T,rfl⟩ := j
  exact ⟨_,front_toggle e S T⟩

/-- Choose the representative on which the reference place reads false. -/
def side (p : X) (a : Set E) : Set X := {q | ∃ n : p ≠ q, link e n ∈ a}

theorem off (p : X) (a : Set E) : p ∉ side e p a := fun ⟨n,_⟩ => n rfl

theorem mem_side {p q : X} (n : p ≠ q) (a : Set E) : q ∈ side e p a ↔ link e n ∈ a :=
  ⟨fun ⟨_,v⟩ => v,fun v => ⟨n,v⟩⟩

theorem fits (p : X) (a : Set E) (x : E) (u : x ∈ node e p) :
    x ∈ front e (side e p a) ↔ x ∈ a := by
  obtain ⟨q,n,rfl⟩ := link_from e u
  rw [link_front,mem_side e n]
  have k := off e p a
  tauto

theorem side_front {p : X} {S : Set X} (h : p ∉ S) : side e p (front e S) = S := by
  ext q
  by_cases n : p = q
  · subst q; exact iff_of_false (off e p _) h
  rw [mem_side e n,link_front]
  tauto

theorem other_side {p : X} {S : Set X} (h : p ∈ S) : side e p (front e S) = Sᶜ := by
  rw [← front_compl e S]
  exact side_front e (fun k => k h)

theorem front_side (p : X) {a : Set E} (i : a ∈ cuts e) : front e (side e p a) = a := by
  obtain ⟨S,rfl⟩ := i
  by_cases k : p ∈ S
  · rw [other_side e k,front_compl]
  rw [side_front e k]

theorem front_eq {S T : Set X} :
    front e S = front e T ↔ S = T ∨ S = Tᶜ := by
  refine ⟨fun h => ?_,?_⟩
  · by_cases g : Nonempty X
    · obtain ⟨p⟩ := g
      have w := congrArg (side e p) h
      by_cases i : p ∈ S
      · rw [other_side e i] at w
        by_cases j : p ∈ T
        · rw [other_side e j] at w
          exact Or.inl (compl_injective w)
        rw [side_front e j] at w
        exact Or.inr (by rw [← w,compl_compl])
      rw [side_front e i] at w
      by_cases j : p ∈ T
      · rw [other_side e j] at w; exact Or.inr w
      rw [side_front e j] at w; exact Or.inl w
    exact .inl (Set.ext fun p => (g ⟨p⟩).elim)
  rintro (rfl|rfl)
  · rfl
  exact front_compl e _

#print axioms front_toggle
#print axioms front_singleton
#print axioms closed
#print axioms fits
#print axioms front_side
#print axioms front_eq

end Records

end GaloisForLFunctions.HTGeometry.Distinctions
