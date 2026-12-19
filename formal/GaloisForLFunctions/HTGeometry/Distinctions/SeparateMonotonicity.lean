import GaloisForLFunctions.HTGeometry.Distinctions.ClosedDiagonals

/-!
# Separate monotonicity survives every minor

Each place can have its own preferred answer. Replacing that
answer preserves the event. Quantifiers preserve this property
and negation reverses the preference. A diagonal cannot occur.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Cubes

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable {U V W o : Set I} {j : I}

variable {E F L M N P Q : Set I}

def Prefers (C : Set (Set I)) (i : I) (o : Set I) :=
  ∀ S ∈ C, ∀ T ∈ block entry ({i} : Set I)ᶜ S, (i ∈ T ↔ i ∈ o) → T ∈ C

def Unate (C : Set (Set I)) := ∀ i, ∃ o, Prefers C i o

theorem Prefers.dual (h : Prefers C i o) : Prefers Cᶜ i oᶜ := by
  intro S s T t e u
  by_cases k : i ∈ S ↔ i ∈ o
  · exact s (h _ u _ (fun _ a => (entry _).symm (t _ a)) k)
  have eq : S = T := by
    ext l
    by_cases d : l = i
    · subst l
      rw [Set.mem_compl_iff] at e
      tauto
    exact (match_iff.mp t _ d).symm
  exact s (eq.symm ▸ u)

theorem Prefers.project (h : Prefers C i o) (A : Set I) : Prefers (possible C A) i o := by
  intro S s T t e
  obtain ⟨U,u,k⟩ := possible_iff.mp s
  apply possible_iff.mpr
  refine ⟨_,h _ u _ (patch_out {i} U T) ((match_iff.mp (patch_in {i} U T) _ rfl).trans e),?_⟩
  apply match_iff.mpr
  intro l a
  by_cases d : l = i
  · subst l; exact match_iff.mp (patch_in {i} U T) _ rfl
  exact (match_iff.mp (patch_out {i} U T) _ d).trans
    ((match_iff.mp k _ a).trans (match_iff.mp t _ d).symm)

theorem Prefers.require (h : Prefers C i o) (A : Set I) : Prefers (rooms C A) i o := by
  simpa only [possible,compl_compl] using (h.dual.project A).dual

theorem Unate.face (h : Unate C) (D S : Set I) : Unate (Cubes.face C D S) := by
  intro i
  by_cases a : i ∈ D
  · refine ⟨S,fun T t U u e => ?_⟩
    have v : U = T := by
      ext l
      by_cases d : l = i
      · subst l; exact e.trans (match_iff.mp t.2 _ a).symm
      exact match_iff.mp u _ d
    exact v.symm ▸ t
  obtain ⟨o,k⟩ := h i
  refine ⟨o,fun T t U u e => ⟨k T t.1 U u e,match_iff.mpr fun l d => ?_⟩⟩
  have n : l ≠ i := fun r => a (r ▸ d)
  exact (match_iff.mp u _ n).trans (match_iff.mp t.2 _ d)

theorem Minor.unate (m : Minor C H) (p : Unate C) : Unate H := by
  induction m with
  | self => exact p
  | all _ A h => exact fun i => (h i).imp fun _ v => v.require A
  | some _ B h => exact fun i => (h i).imp fun _ v => v.project B
  | fix _ D o h => exact h.face D o
  | neg _ h =>
    intro i
    obtain ⟨o,v⟩ := h i
    exact ⟨_,v.dual⟩

theorem Prefers.full (h : Prefers C i o) (s : S ∈ C) (n : ¬(i ∈ S ↔ i ∈ o)) :
    S ∈ rooms C {i} := by
  intro T t
  by_cases k : i ∈ T ↔ i ∈ o
  · exact h _ s _ t k
  have e : T = S := by
    ext l
    by_cases d : l = i
    · subst l; tauto
    exact match_iff.mp t _ d
  exact e.symm ▸ s

theorem Unate.localOrders (p : Unate C) : LocalOrders C := by
  by_contra w
  obtain ⟨S,T,i,a,j,b,n,m⟩ := diagonal_local.mp w
  obtain ⟨o,h⟩ := m.unate p i
  have k : (rooms (diagonal i j S T) {i}).Nonempty := by
    by_cases r : i ∈ S ↔ i ∈ o
    · exact ⟨T,h.full (.inr (fun _ _ => (entry _).refl _)) (fun f => a (f.trans r.symm))⟩
    exact ⟨S,h.full (.inl (fun _ _ => (entry _).refl _)) r⟩
  exact k.ne_empty (diagonal_excludes b n)

#print axioms Prefers.dual
#print axioms Prefers.project
#print axioms Prefers.require
#print axioms Unate.face
#print axioms Minor.unate
#print axioms Prefers.full
#print axioms Unate.localOrders

end Cubes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
