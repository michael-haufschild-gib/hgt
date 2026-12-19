import GaloisForLFunctions.HTGeometry.Distinctions.WithoutChoosingOutputs

/-!
# When a succession of changes has exactly one result

Allow every item an arbitrary set of alternative outputs. A result is any output rule with the same observations as the succession, in all contexts. The criterion is that every point and the empty set are closed.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

variable {u v w : X → Set X}

open Incomplete

def pure (p : X → X) : X → Set X := fun x => {p x}

theorem pure_out (p : X → X) : out (pure p) = Set.image p :=
  funext (out_ordinary _)

theorem pure_possible : Possible M (pure p) ↔ Keeps M p := by
  rw [possible_iff,pure_out,ordinary]

theorem unchanged (s : Simple M) (b : Same M (out u) id) : u = pure id := by
  apply funext
  intro x
  have j := b {x}
  rw [out_one,id_eq] at j
  exact s x _ j

/-- All changes at point level have one output, and it is reversible. -/
theorem deterministic (s : Simple M) (k : Few M) (a : Possible M u) :
    ∃ p : Equiv.Perm X, Keeps M p ∧ u = pure p := by
  obtain ⟨p,⟨h,e⟩,_⟩ := (representation k s).mp (possible_iff.mp a)
  exact ⟨p,h,funext fun x => (out_one _ _).symm.trans (e.one s x)⟩

theorem replace_one (e : profile M S = profile M {x}) :
    ∃ u, u x = S ∧ Same M (out u) id ∧ Possible M u := by
  let u : X → Set X := fun t => if t = x then S else {t}
  have a (U : Set X) (n : x ∉ U) : out u U = U := by
    apply Set.ext
    intro y
    rw [out_mem]
    constructor
    · rintro ⟨z,l,t⟩
      have d : z ≠ x := fun h => n (h ▸ l)
      rw [show u z = {z} from if_neg d] at t
      exact Set.mem_singleton_iff.mp t ▸ l
    intro t
    exact ⟨y,t,by rw [show u y = {y} from if_neg (fun d : y = x => n (d ▸ t))]
                  exact Set.mem_singleton _⟩
  have b : Same M (out u) id := by
    intro U
    by_cases h : x ∈ U
    · have l : x ∉ U \ {x} := fun m => m.2 rfl
      have f : {x} ∪ (U \ {x}) = U :=
        Set.singleton_union.trans (Set.insert_sdiff_self_of_mem h)
      rw [id_eq,← f,out_union,out_one,a _ l,show u x = S from if_pos rfl]
      exact add_context e _
    rw [id_eq,a _ h]
  exact ⟨u,if_pos rfl,b,fun U => same_mark (b U)⟩

/-- An operational test for simplicity valid without finiteness. -/
theorem invisible_iff :
    (∀ u, Same M (out u) id → u = pure id) ↔ Simple M := by
  refine ⟨fun h x S e => ?_,fun s _ => unchanged s⟩
  obtain ⟨u,a,b,_⟩ := replace_one e
  exact a.symm.trans (congrFun (h u b) x)

/-- Composition as equality of the resulting observations. -/
theorem unique_law (k : Few M) :
    (∀ u v, Possible M u → Possible M v →
      ∃! w, Possible M w ∧ After M (out u) (out v) (out w)) ↔ Simple M := by
  have i : out (pure (id : X → X)) = id := by
    rw [pure_out]
    exact funext Set.image_id
  constructor
  · intro l x S e
    obtain ⟨u,a,b,t⟩ := replace_one e
    have r : Possible M (pure id) := possible_iff.mpr (by rw [i];exact idle M)
    have n := l _ _ r r
    simp only [i] at n
    have c : u = pure id := n.unique ⟨t,after_iff.mpr b⟩
      ⟨r,by rw [i]; exact after_iff.mpr (fun _ => rfl)⟩
    exact a.symm.trans (congrFun c x)
  intro s u v a b
  obtain ⟨p,h,rfl⟩ := deterministic s k a
  obtain ⟨q,l,rfl⟩ := deterministic s k b
  have same (p : X → X) : Acts M (out (pure p)) p := by
    rw [pure_out]
    exact fun _ => rfl
  have r := law (H := out (pure (p ∘ q))) (same p) (same q) (possible_iff.mp a) k
  refine ⟨pure (p ∘ q),⟨pure_possible.mpr (h.comp l),r.mpr (same _)⟩,?_⟩
  intro w b
  have t := (law (same p) (same q) (possible_iff.mp a) k).mp b.2
  exact funext fun x => (out_one _ _).symm.trans (t.one s x)

#print axioms pure_out
#print axioms pure_possible
#print axioms unchanged
#print axioms deterministic
#print axioms replace_one
#print axioms invisible_iff
#print axioms unique_law

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
