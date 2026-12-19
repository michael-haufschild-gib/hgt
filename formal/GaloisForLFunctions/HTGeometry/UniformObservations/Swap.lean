import GaloisForLFunctions.HTGeometry.UniformObservations.Activation

/-!
# Reversible exchange and composition

A binary response produces an involution of ordered pairs. Exchanging
adjacent pairs satisfies both braid orders and reduces to a single
exchange of the outside pair. Forgetting the order gives precisely
the relation activated by an input set. Pair activation and the absence
of collisions on triples are therefore necessary as well as sufficient.
-/

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

open Activation
variable {E : Type*} {N : Set (Set E)} {m : E → E → E} {S : Set E} {a b x y : E}

/-- On touching alternatives both must be present. On a compatible
pair all its common blockers must be present. -/
def Gate (N : Set (Set E)) (S : Set E) (x y : E) : Prop :=
  (Touch N x y ∧ x ∈ S ∧ y ∈ S) ∨ Lit N S x y

def exchange (m : E → E → E) (p : E × E) : E × E := (m p.1 p.2,m p.2 p.1)

def firstTwo (m : E → E → E) (p : E × E × E) := (m p.1 p.2.1,m p.2.1 p.1,p.2.2)
def lastTwo (m : E → E → E) (p : E × E × E) := (p.1,m p.2.1 p.2.2,m p.2.2 p.2.1)
def outside (m : E → E → E) (p : E × E × E) := (m p.1 p.2.2,p.2.1,m p.2.2 p.1)

namespace Binary.Responds

variable (h : Responds N m)
include h

theorem no_unit (e : E) (l : ∀ x, m e x = x) (r : ∀ x, m x e = x) : Subsingleton E := by
  constructor
  intro x y
  have p := (h.collapse x y e).1
  have q := (h.collapse e x y).2
  rw [r,r] at p
  rw [l,l] at q
  exact p.symm.trans q

theorem exchange_back (x y : E) : m (m x y) (m y x) = x := by
  rw [(h.collapse _ _ _).1,(h.collapse _ _ _).2,h.self]

theorem involutive : Function.Involutive (exchange m) :=
  fun p => Prod.ext (h.exchange_back _ _) (h.exchange_back _ _)

/-- No exchange or braid identity was assumed of the binary trial. -/
theorem braid (p : E × E × E) :
    firstTwo m (lastTwo m (firstTwo m p)) = outside m p ∧
    lastTwo m (firstTwo m (lastTwo m p)) = outside m p := by
  simp only [firstTwo,lastTwo,outside,(h.collapse _ _ _).1,(h.collapse _ _ _).2,
    h.self,and_self]

theorem changes (n : ¬ Touch N x y) : ¬ Touch N (m x y) (m y x) := by
  intro t
  rcases h.1 _ _ t with p|p
  · rw [h.exchange_back] at p
    exact n (p.symm ▸ (h.reversed.reaches y x).flip)
  · rw [h.exchange_back] at p
    exact n (p.symm ▸ (h.reaches y x).flip)

theorem gates :
    Gate N S x y ↔ m x y ∈ S ∧ m y x ∈ S := by
  have all : Gate N S x y ↔ ∀ z, Answer N x y z → z ∈ S := by
    constructor
    · rintro (⟨u,l,r⟩|⟨u,p⟩) z (⟨t,e⟩|⟨t,w⟩)
      · rcases e with rfl|rfl
        · exact l
        exact r
      · exact (t u).elim
      · exact (u t).elim
      · exact p z w.1 w.2
    · intro p
      by_cases t : Touch N x y
      · exact .inl ⟨t,p x (.inl ⟨t,.inl rfl⟩),p y (.inl ⟨t,.inr rfl⟩)⟩
      exact .inr ⟨t,fun z u v => p z (.inr ⟨t,u,v⟩)⟩
  rw [all]
  simp only [h.unordered]
  exact ⟨fun p => ⟨p _ (.inl rfl),p _ (.inr rfl)⟩,by
    rintro ⟨u,v⟩ _ (rfl|rfl)
    · exact u
    · exact v⟩

theorem lit (n : ¬ Touch N x y) : Lit N S x y ↔ m x y ∈ S ∧ m y x ∈ S := by
  rw [← h.gates,Gate,or_iff_right (fun p => n p.1)]

theorem pairs : Pairs N := by
  intro x y n
  have ne : x ≠ y := fun e => n (.inl e)
  have t := h.changes n
  refine ⟨m x y,m y x,?_,?_,?_⟩ <;>
    simp only [h.lit t,h.exchange_back,Set.mem_insert_iff,Set.mem_singleton_iff,
      ne,Ne.symm ne,or_true,true_or,true_and,and_true,not_false_eq_true]

/-- A joint input gives a partial involution, even on infinite sets. -/
theorem deterministic (u : Compatible N S) (p : Gate N S a x) (q : Gate N S a y) : x = y := by
  obtain ⟨l,r⟩ := h.gates.mp p
  obtain ⟨v,w⟩ := h.gates.mp q
  have b := u l v (h.2.1 a x y).1
  have c := u r w (h.2.1 a x y).2
  exact (h.exchange_back x a).symm.trans ((congrArg₂ m c b).trans (h.exchange_back y a))

theorem triples : Triples N := by
  intro x y z n p q a b c u v
  apply h.deterministic _ (.inr u) (.inr v)
  intro i hi j hj t
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    first | rfl | exact (n t).elim | exact (n t.flip).elim |
      exact (p t).elim | exact (p t.flip).elim | exact (q t).elim | exact (q t.flip).elim

/-- The gate has no collisions precisely on compatible inputs. -/
theorem detects :
    Compatible N S ↔ ∀ ⦃a x y⦄, Gate N S a x → Gate N S a y → x = y := by
  refine ⟨fun p _ _ _ => h.deterministic p,?_⟩
  intro k x a y b t
  exact k (.inl ⟨.inl rfl,a,a⟩) (.inl ⟨t,a,b⟩)

end Binary.Responds

theorem activation_iff (N : Set (Set E)) :
    Pairs N ∧ Triples N ↔ ∃ m, Binary.Responds N m :=
  ⟨fun p => sufficient p.1 p.2,fun ⟨_,h⟩ => ⟨h.pairs,h.triples⟩⟩

/-- Every unordered experiment of any arity can be recovered from the two tests. -/
theorem gate_recovery (flag : Flag N) (u : Pairs N) (v : Triples N) (S : Set E) :
    S ∈ N ↔ ∀ ⦃a x y⦄, Gate N S a x → Gate N S a y → x = y := by
  obtain ⟨m,h⟩ := sufficient u v
  exact (flag S).trans h.detects

#print axioms Binary.Responds.no_unit
#print axioms Binary.Responds.involutive
#print axioms Binary.Responds.braid
#print axioms Binary.Responds.gates
#print axioms Binary.Responds.deterministic
#print axioms activation_iff
#print axioms gate_recovery

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
