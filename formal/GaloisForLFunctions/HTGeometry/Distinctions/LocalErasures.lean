import GaloisForLFunctions.HTGeometry.Distinctions.AllCompletions

/-!
# Erasing information from an arbitrary population

Retain all readings on a region. An output reading on another
region must depend only on input readings on the overlap.
Neither an algebra of operators nor additivity is assumed.
All equalities concern populations on the given records.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Erasures

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] [AddCommGroup R] {w v : Set I → R}

variable {p q : (Set I → R) → Set I → R} {F : Set I → (Set I → R) → Set I → R}

def Erases (C : Set (Set I)) (A : Set I) (p : (Set I → R) → Set I → R) :=
  (∀ w, Supported C w → Supported C (p w)) ∧
  (∀ w, Supported C w → Agree (p w) w A) ∧
  ∀ B w v, Supported C w → Supported C v → Agree w v (A ∩ B) → Agree (p w) (p v) B

theorem Erases.determined (a : Erases C A p) (s : Supported C w) (t : Supported C v)
    (k : Agree w v A) : p w = p v :=
  agree_all.mp (a.2.2 _ w v s t (k.mono Set.inter_subset_left))

theorem Erases.kernel (a : Erases C A p) (s : Supported C w) (t : Supported C v) :
    p w = p v ↔ Agree w v A := by
  refine ⟨fun e => (a.2.1 _ s).symm.trans ?_,a.determined s t⟩
  rw [e]
  exact a.2.1 _ t

theorem Erases.comp (a : Erases C A p) (b : Erases C B q) : Erases C (A ∩ B) (p ∘ q) := by
  refine ⟨fun _ s => a.1 _ (b.1 _ s),fun _ s => ?_,fun D _ _ s t k => ?_⟩
  · exact ((a.2.1 _ (b.1 _ s)).mono Set.inter_subset_left).trans
      ((b.2.1 _ s).mono Set.inter_subset_right)
  exact a.2.2 D _ _ (b.1 _ s) (b.1 _ t) (b.2.2 _ _ _ s t
    (k.mono fun _ v => ⟨⟨v.2.1,v.1⟩,v.2.2⟩))

theorem Erases.absorb (a : Erases C A p) (b : Erases C B q)
    (l : A ⊆ B) (s : Supported C w) : p (q w) = p w :=
  a.determined (b.1 _ s) s ((b.2.1 _ s).mono l)

theorem Erases.repeat (a : Erases C A p) (b : Erases C B q)
    (s : Supported C w) : p (q (p w)) = p (q w) :=
  (a.comp b).absorb a Set.inter_subset_left s

def Stable (C : Set (Set I)) (F : Set I → (Set I → R) → Set I → R) :=
  (∀ A, Erases C A (F A)) ∧
  ∀ A B, B ⊆ A → ∀ w, Supported C w → F A (F B w) = F B w

theorem Stable.product (h : Stable C F) (s : Supported C w) (A B : Set I) :
    F A (F B w) = F (A ∩ B) w := by
  have t := ((h.1 A).comp (h.1 B)).absorb (h.1 (A ∩ B)) Set.Subset.rfl s
  simp only [Function.comp_apply,h.2 B _ Set.inter_subset_right w s,
    h.2 A _ Set.inter_subset_left w s] at t
  exact t.symm

theorem Stable.commute (h : Stable C F) (s : Supported C w) (A B : Set I) :
    F A (F B w) = F B (F A w) := by rw [h.product s,h.product s,Set.inter_comm]

theorem stable_iff (a : ∀ A, Erases C A (F A)) : Stable C F ↔
    ∀ A B w, Supported C w → F A (F B w) = F B (F A w) :=
  ⟨fun t A B _ s => t.commute s A B,fun e =>
    ⟨a,fun A B l _ s => (e A B _ s).trans ((a B).absorb (a A) l s)⟩⟩

#print axioms Erases.determined
#print axioms Erases.kernel
#print axioms Erases.comp
#print axioms Erases.absorb
#print axioms Erases.repeat
#print axioms Stable.product
#print axioms Stable.commute
#print axioms stable_iff

end Erasures

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
