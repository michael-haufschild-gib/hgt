import GaloisForLFunctions.HTGeometry.UniformObservations.Signals

/-!
# Composition from conservation and three-point stability

For a compatible input the untyped signal should come back unchanged
under the matrix cubic. Losslessness suffices on inputs of size at most
two. Checking stability on compatible triples is precisely the extra
condition for there to be a coherent binary response on the entire set.
-/

open Matrix
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

open Activation

variable {E : Type*} {N : Set (Set E)} {S : Set E} {a b x y : E}

theorem Gate.flip (p : Gate N S x y) : Gate N S y x := by
  rcases p with ⟨t,h,k⟩|⟨n,r⟩
  · exact .inl ⟨t.flip,k,h⟩
  exact .inr ⟨fun e => n e.flip,fun z l r' => r z r'.flip l.flip⟩

theorem gate_matching (N : Set (Set E)) (S : Set E) :
    Matching (Gate N S) ↔ ∀ ⦃a x y⦄, Gate N S a x → Gate N S a y → x = y :=
  ⟨And.left,fun f => ⟨f,fun _ _ _ p q => f p.flip q.flip⟩⟩

theorem gate_pair_exact (h : Pairs N) (n : ¬ Touch N x y) {u v}
    (q : Opposite N u v x y) (p : Lit N {x,y} a b) :
    (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  have both : Opposite N a b x y := by
    obtain ⟨i,j,g⟩ := h.partner p.1
    have r := h.reciprocal p.1 g
    have ixy := p.2 i r.left.1 r.left.2
    have jxy := p.2 j r.right.1 r.right.2
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ixy jxy
    rcases ixy with rfl|rfl <;> rcases jxy with rfl|rfl
    · exact (g.1 (.inl rfl)).elim
    · exact r
    · exact ⟨p.1,fun w => (r.2 w).trans or_comm⟩
    · exact (g.1 (.inl rfl)).elim
  have aux := h.reciprocal n q
  rcases (aux.2 a).mp ⟨both.left.1.flip,both.right.1⟩ with e|e <;>
    rcases (aux.2 b).mp ⟨both.left.2,both.right.2.flip⟩ with f|f
  · exact (p.1 (.inl (e.trans f.symm))).elim
  · exact .inl ⟨e,f⟩
  · exact .inr ⟨e,f⟩
  · exact (p.1 (.inl (e.trans f.symm))).elim

variable [Fintype E]

def Stable (N : Set (Set E)) (S : Set E) : Prop :=
  cube (signal N (indicator S)) = signal N (indicator S)

theorem stable_iff (N : Set (Set E)) (S : Set E) :
    Stable N S ↔ ∀ ⦃a x y⦄, Gate N S a x → Gate N S a y → x = y := by
  rw [Stable,signal_mask,cube,fixed_iff,gate_matching]

theorem stable_compatible (p : Stable N S) : Compatible N S := by
  intro x a y b t
  exact (stable_iff N S).mp p (.inl ⟨.inl rfl,a,a⟩) (.inl ⟨t,a,b⟩)

theorem Activation.Pairs.stable_one (h : Pairs N) (x : E) : Stable N {x} := by
  apply (stable_iff _ _).mpr
  intro a b c p q
  have k := Finset.card_le_one.mp (h.lossless.counts.1 x).le (a,b)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩) (a,c)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩)
  exact (Prod.mk.inj k).2

theorem Activation.Pairs.stable_two (h : Pairs N) (n : ¬ Touch N x y) : Stable N {x,y} := by
  obtain ⟨u,v,q⟩ := h.partner n
  have single {a b} (t : Touch N a b) (l : a ∈ ({x,y} : Set E)) (r : b ∈ ({x,y} : Set E)) :
      a = b := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at l r
    rcases l with rfl|rfl <;> rcases r with rfl|rfl
    · rfl
    · exact (n t).elim
    · exact (n t.flip).elim
    · rfl
  have out {a b} (p : Lit N {x,y} a b) (e : a ∈ ({x,y} : Set E)) : False := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at e
    rcases gate_pair_exact h n q p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases e with rfl|rfl
    · exact n q.right.1
    · exact n q.left.1.flip
    · exact n q.right.2.flip
    · exact n q.left.2
  apply (stable_iff _ _).mpr
  intro a b c p r
  rcases p with ⟨t,l,k⟩|p <;> rcases r with ⟨t',l',k'⟩|r
  · exact (single t l k).symm.trans (single t' l' k')
  · exact (out r l).elim
  · exact (out p l').elim
  · rcases gate_pair_exact h n q p with ⟨e,f⟩|⟨e,f⟩ <;>
      rcases gate_pair_exact h n q r with ⟨e',f'⟩|⟨e',f'⟩
    · exact f.trans f'.symm
    · exact (q.1 (.inl (e.symm.trans e'))).elim
    · exact (q.1 (.inl (e'.symm.trans e))).elim
    · exact f.trans f'.symm

theorem Binary.Responds.stable {m : E → E → E} (h : Binary.Responds N m) :
    Stable N S ↔ Compatible N S := (stable_iff _ _).trans h.detects.symm

theorem conservation_and_triples (N : Set (Set E)) :
    (Lossless N ∧ ∀ x y z, ¬ Touch N x y → ¬ Touch N y z → ¬ Touch N x z →
        Stable N {x,y,z}) ↔ ∃ m, Binary.Responds N m := by
  constructor
  · rintro ⟨p,q⟩
    apply sufficient ((lossless_iff N).mp p)
    intro x y z u v w a b c s t
    exact (stable_iff _ _).mp (q _ _ _ u v w) (.inr s) (.inr t)
  · rintro ⟨m,h⟩
    refine ⟨h.pairs.lossless,fun x y z u v w => h.stable.mpr ?_⟩
    intro a i b j k
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at i j
    rcases i with rfl|rfl|rfl <;> rcases j with rfl|rfl|rfl <;>
      first | rfl | exact (u k).elim | exact (u k.flip).elim |
        exact (v k).elim | exact (v k.flip).elim | exact (w k).elim | exact (w k.flip).elim

#print axioms stable_iff
#print axioms Activation.Pairs.stable_one
#print axioms Activation.Pairs.stable_two
#print axioms Binary.Responds.stable
#print axioms conservation_and_triples

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
