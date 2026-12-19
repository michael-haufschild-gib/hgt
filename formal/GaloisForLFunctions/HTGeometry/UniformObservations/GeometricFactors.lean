import GaloisForLFunctions.HTGeometry.UniformObservations.CommonBlockers
import GaloisForLFunctions.HTGeometry.UniformObservations.Flags

/-!
# Factorization stated only with exclusions and counts

Three natural numbers are related when the third is the minimum number
of vertices needed for the wedge of the first two sizes. No product,
divisibility relation or chosen factorization enters the definitions.
The comparison with uniform observations lets us use exchange of
successive refinements to prove uniqueness up to permutation.
-/

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Geometry

/-- A positive-size combination obtained by comparing all finite completions. -/
def Combines (a b n : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ IsLeast (possibleSizes (Cross.wedge (a-1) (b-1))) n

/-- Every way to produce the size has a trivial input. -/
def Atomic (n : ℕ) : Prop :=
  1 < n ∧ ∀ a b, Combines a b n → a = 1 ∨ b = 1

/-- Repeatedly split off a size which cannot itself be split. -/
def Resolves : List ℕ → ℕ → Prop
  | [], n => n = 1
  | p :: l, n => Atomic p ∧ ∃ k, Resolves l k ∧ Combines p k n

variable {a b c k n : ℕ}

theorem combines_iff : Combines a b n ↔ 0 < a ∧ 0 < b ∧ a*b = n := by
  have eq (ha : 0 < a) (hb : 0 < b) : IsLeast (possibleSizes (Cross.wedge (a-1) (b-1))) (a*b) := by
    have h := Cross.minimum (a-1) (b-1)
    rwa [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb] at h
  exact ⟨fun ⟨ha,hb,h⟩ => ⟨ha,hb,(eq ha hb).unique h⟩,fun ⟨ha,hb,h⟩ => ⟨ha,hb,h ▸ eq ha hb⟩⟩

theorem unique (ha : 0 < a) (hb : 0 < b) : ∃! n, Combines a b n :=
  ⟨_,combines_iff.mpr ⟨ha,hb,rfl⟩,fun _ h => (combines_iff.mp h).2.2.symm⟩

theorem reassociate :
    (∃ i, Combines a b i ∧ Combines i c n) ↔ (∃ j, Combines b c j ∧ Combines a j n) := by
  simp only [combines_iff]
  constructor
  · rintro ⟨_,⟨ha,hb,rfl⟩,_,hc,rfl⟩
    exact ⟨_,⟨hb,hc,rfl⟩,ha,Nat.mul_pos hb hc,(mul_assoc _ _ _).symm⟩
  · rintro ⟨_,⟨hb,hc,rfl⟩,ha,_,rfl⟩
    exact ⟨_,⟨ha,hb,rfl⟩,Nat.mul_pos ha hb,hc,mul_assoc _ _ _⟩

theorem cut_iff (X : Type*) [Fintype X] [Nonempty X] :
    Combines a b (Fintype.card X) ↔ ∃ q : Shape X, q.width = a ∧ q.outcomes = b := by
  rw [combines_iff,Shape.cut_iff]
  refine ⟨fun h => h.2.2,fun h => ?_⟩
  have pos : 0 < a*b := h.symm ▸ (Fintype.card_pos (α := X))
  exact ⟨Nat.pos_of_mul_pos_right pos,Nat.pos_of_mul_pos_left pos,h⟩

theorem atomic_iff : Atomic n ↔ Nat.Prime n := by
  constructor
  · rintro ⟨p,h⟩
    refine Nat.prime_def.mpr ⟨p,?_⟩
    rintro a ⟨b,e⟩
    have pos : 0 < a*b := e ▸ (show 0 < n by omega)
    rcases h a b (combines_iff.mpr
        ⟨Nat.pos_of_mul_pos_right pos,Nat.pos_of_mul_pos_left pos,e.symm⟩) with g|g
    · exact .inl g
    · exact .inr (by rw [e,g,mul_one])
  · intro p
    refine ⟨p.two_le,fun a b g => ?_⟩
    obtain ⟨ha,_,e⟩ := combines_iff.mp g
    rcases p.eq_one_or_self_of_dvd a ⟨b,e.symm⟩ with eq|eq
    · exact .inl eq
    · exact .inr ((Nat.mul_eq_left ha.ne').mp (e.trans eq.symm))

theorem resolves_iff (l : List ℕ) (n : ℕ) :
    Resolves l n ↔ (∀ p ∈ l, Nat.Prime p) ∧ l.prod = n := by
  induction l generalizing n with
  | nil =>
    simp only [Resolves,List.prod_nil,List.not_mem_nil,false_implies,implies_true,true_and,eq_comm]
  | cons p l ih =>
    simp only [Resolves,atomic_iff,ih,combines_iff,List.forall_mem_cons,List.prod_cons]
    constructor
    · rintro ⟨hp,_,⟨q,rfl⟩,_,_,g⟩
      exact ⟨⟨hp,q⟩,g⟩
    · rintro ⟨⟨hp,q⟩,g⟩
      exact ⟨hp,_,⟨q,rfl⟩,hp.pos,List.prod_pos (fun a h => (q a h).pos),g⟩

/-- Existence, uniqueness up to permutation and realization of every
permutation, stated without a multiplicative operation. -/
theorem factorization (pos : 0 < n) :
    ∃ l : List ℕ, Resolves l n ∧ ∀ k, Resolves k n ↔ l.Perm k := by
  letI : NeZero n := ⟨pos.ne'⟩
  obtain ⟨l,h⟩ := Shape.factorization (Fin n)
  simp only [Fintype.card_fin,← resolves_iff] at h
  exact ⟨l,(h _).mpr (.refl _),h⟩

#print axioms combines_iff
#print axioms unique
#print axioms reassociate
#print axioms cut_iff
#print axioms atomic_iff
#print axioms factorization

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Geometry
