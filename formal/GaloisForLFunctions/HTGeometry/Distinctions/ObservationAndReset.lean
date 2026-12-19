import GaloisForLFunctions.HTGeometry.Distinctions.QuantifierComposition

/-!
# The same algebra on events and on records

For an increasing event, existential variation is evaluated by
answering yes everywhere in that region and universal variation
by answering no. The resulting record maps distinguish all
plans by testing the single-place increasing events.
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

def Increasing (C : Set (Set I)) := ∀ S ∈ C, ∀ T, S ⊆ T → T ∈ C

theorem Increasing.some (h : Increasing C) :
    S ∈ possible C A ↔ S ∪ A ∈ C := by
  rw [possible_iff]
  constructor
  · rintro ⟨T,t,k⟩
    exact h _ t _ fun _ a => or_iff_not_imp_right.mpr fun n =>
      (match_iff.mp k _ n).mp a
  exact fun k => ⟨_,k,match_iff.mpr fun i v => or_iff_left v⟩

theorem Increasing.every (h : Increasing C) : S ∈ rooms C A ↔ S \ A ∈ C :=
  ⟨fun s => s (match_iff.mpr fun _ n => and_iff_left n),
    fun s _ t => h _ s _ fun _ m => (match_iff.mp t _ m.2).mpr m.1⟩

theorem Increasing.room (h : Increasing C) (A : Set I) : Increasing (rooms C A) :=
  fun _ s _ k => h.every.mpr (h _ (h.every.mp s) _ fun _ m => ⟨k m.1,m.2⟩)

theorem Increasing.projection (h : Increasing C) (A : Set I) : Increasing (possible C A) :=
  fun _ s _ k => h.some.mpr (h _ (h.some.mp s) _ fun _ m => Or.imp_left (fun a => k a) m)

theorem Increasing.commuting (h : Increasing C) : Commuting C := by
  intro A B t
  ext S
  rw [(h.projection B).every,h.some,(h.room A).some,h.every]
  have e : S \ A ∪ B = (S ∪ B) \ A := by
    ext i
    have k : i ∈ B → i ∉ A := fun m => Set.disjoint_right.mp t m
    simp only [Set.mem_union,Set.mem_sdiff]; tauto
  rw [e]

namespace Plan

variable {p q r : Plan I}

def replace (p : Plan I) (S : Set I) := (S \ p.every) ∪ p.some

theorem on_increasing (p : Plan I) (h : Increasing C) :
    S ∈ p.check C ↔ p.replace S ∈ C := by
  rw [check,← h.commuting _ _ p.apart,(h.projection _).every,h.some]
  exact Iff.rfl

def asks (i : I) := {S : Set I | i ∈ S}

theorem probes (i : I) : Increasing (asks i) := fun _ a _ k => k a

theorem replace_next (p q : Plan I) (S : Set I) :
    (p.next q).replace S = p.replace (q.replace S) := by
  ext i
  change (p.next q).replace S ∈ asks i ↔ p.replace (q.replace S) ∈ asks i
  rw [← on_increasing _ (probes i),← on_increasing _ (probes i),← apply_next (probes i).commuting]
  exact q.on_increasing (((probes i).room _).projection _)

theorem positive_part (p : Plan I) : p.replace ∅ = p.some := by simp [replace]

theorem negative_part (p : Plan I) : p.replace Set.univ = p.everyᶜ := by
  ext i
  exact ⟨fun h => h.elim And.right (fun k => Set.disjoint_right.mp p.apart k),
    fun h => Or.inl ⟨trivial,h⟩⟩

theorem faithful (h : ∀ S, p.replace S = q.replace S) : p = q := by
  apply ext
  · apply compl_injective
    rw [← p.negative_part,← q.negative_part,h]
  rw [← p.positive_part,← q.positive_part,h]

theorem detected (h : ∀ i, p.check (asks i) = q.check (asks i)) : p = q := by
  apply faithful
  intro S
  ext i
  exact (p.on_increasing (probes i)).symm.trans ((Set.ext_iff.mp (h i) S).trans
    (q.on_increasing (probes i)))

theorem on_all : p = q ↔ ∀ C, Commuting C → p.check C = q.check C :=
  ⟨fun e _ _ => e ▸ rfl,fun h => detected fun i => h _ (probes i).commuting⟩

end Plan

#print axioms Increasing.commuting
#print axioms Plan.on_increasing
#print axioms Plan.replace_next
#print axioms Plan.faithful
#print axioms Plan.detected
#print axioms Plan.on_all

end Cubes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
