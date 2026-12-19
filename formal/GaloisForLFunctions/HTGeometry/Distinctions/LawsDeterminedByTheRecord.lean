import GaloisForLFunctions.HTGeometry.Distinctions.EveryPermittedAction

/-!
# Composing changes by comparing observations

The observational criterion determines the action of every result on points. Strict uniqueness on all samples requires separation of all samples. Individual undetectable replacements witness both sharp boundaries.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

open Incomplete

/-- A possible result of two stages has to reproduce their observations
in every surrounding sample. -/
def After (M : Set (Set X)) (F G H : Set X → Set X) :=
  ∀ S T, H S ∪ T ∈ M ↔ F (G S) ∪ T ∈ M

theorem after_iff : After M F G H ↔ Same M H (F ∘ G) :=
  ⟨fun t S => profiles.mpr (t S),fun t S => profiles.mp (t S)⟩

theorem Acts.comp (a : Acts M F p) (b : Acts M G q) (h : Permitted M F) (k : Few M) :
    Acts M (F ∘ G) (p ∘ q) := by
  intro S
  rw [Function.comp_apply,Set.image_comp]
  exact ((h.respects (h.covers k)).mpr (b S)).trans (a _)

theorem law (a : Acts M F p) (b : Acts M G q) (h : Permitted M F) (k : Few M) :
    After M F G H ↔ Acts M H (p ∘ q) := by
  rw [after_iff]
  have t := a.comp b h k
  exact ⟨fun e S => (e S).trans (t S),fun e S => (e S).trans (t S).symm⟩

theorem observational_inverse (k : Few M) (s : Simple M) (h : Permitted M F) :
    ∃ G, Permitted M G ∧ After M F G id ∧ After M G F id := by
  obtain ⟨p,⟨g,a⟩,_⟩ := (representation k s).mp h
  obtain ⟨q,b,t,r⟩ := g.inverse p.bijective
  have u := ordinary.mpr b
  have c : Acts M (Set.image q) q := fun _ => rfl
  have l : Acts M id id := fun S => by rw [Set.image_id,id_eq]
  refine ⟨_,u,(law a c h k).mpr ?_,(law c a u k).mpr ?_⟩
  · rwa [r]
  rwa [t]

/-- No alternative result, even on samples with several items. -/
theorem strict_iff (g : Complete M) :
    (∀ F G, Permitted M F → Permitted M G → ∃! H, Permitted M H ∧ After M F G H) ↔
      Function.Injective (profile M) := by
  constructor
  · intro h S T e
    let V : Set X → Set X := fun U => if U = T then S else U
    have t : Same M V id := by
      intro U
      change profile M (if U = T then S else U) = profile M U
      split
      · subst U
        exact e
      rfl
    have b := h id id (idle M) (idle M)
    have a : V = id := b.unique ⟨t.allowed g (idle M),after_iff.mpr t⟩
      ⟨idle M,after_iff.mpr (fun _ => rfl)⟩
    simpa only [V,if_pos rfl,id_eq] using congrFun a T
  intro f F G h b
  exact ⟨_,⟨h.comp b,after_iff.mpr (fun _ => rfl)⟩,fun _ h =>
    funext fun S => f ((after_iff.mp h.2) S)⟩

/-- Replacing one sample by an indistinguishable one is always allowed,
even without closure under infinite simultaneous replacements. -/
theorem one_change (e : profile M S = profile M T) :
    Permitted M (fun U => if U = T then S else U) := by
  intro A
  let f : Set X → Set X := fun U => if U = T then S else U
  have eq (B : Set (Set X)) (n : T ∉ B) : f '' B = B := by
    apply Set.ext
    intro U
    constructor
    · rintro ⟨V,t,rfl⟩
      have j : V ≠ T := fun g => n (g ▸ t)
      simpa only [f,if_neg j] using t
    exact fun t => ⟨U,t,if_neg (fun k : U = T => n (k ▸ t))⟩
  change ⋃₀ (f '' A) ∈ M ↔ ⋃₀ A ∈ M
  by_cases b : T ∈ A
  · have l : T ∉ A \ {T} := fun t => t.2 rfl
    have j : f T = S := if_pos rfl
    have w := profiles.mp e (⋃₀ (A \ {T}))
    have a : insert T (A \ {T}) = A := Set.insert_sdiff_self_of_mem b
    rw [← a,Set.image_insert_eq,j,eq _ l,Set.sUnion_insert,Set.sUnion_insert]
    exact w
  rw [eq _ b]

/-- The exact point test for deterministic reversible action. -/
theorem necessary_and_sufficient (k : Few M) :
    (∀ F, Permitted M F → ∃ p : Equiv.Perm X, ∀ x, F {x} = {p x}) ↔ Simple M := by
  refine ⟨fun w x S g => ?_,fun s _ h => h.points k s⟩
  obtain ⟨p,b⟩ := w _ (one_change g)
  have r : p x = x := by
    by_contra l
    have n : ({p x} : Set X) ≠ {x} := fun h => l (Set.singleton_injective h)
    have h := b (p x)
    rw [if_neg n] at h
    exact l (p.injective (Set.singleton_injective h).symm)
  have h := b x
  rwa [if_pos rfl,r] at h

#print axioms after_iff
#print axioms Acts.comp
#print axioms law
#print axioms observational_inverse
#print axioms strict_iff
#print axioms one_change
#print axioms necessary_and_sufficient

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
