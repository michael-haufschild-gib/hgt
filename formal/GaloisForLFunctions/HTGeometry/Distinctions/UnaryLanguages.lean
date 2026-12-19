import GaloisForLFunctions.HTGeometry.Distinctions.UncertaintySupport
import GaloisForLFunctions.HTGeometry.Distinctions.OrderExtremes

/-!
# Losses of unary questions and anonymous observations

Take all questions on an arbitrary type X. A restricted
language identifies inputs exactly when they agree on every
retained question. The upper and lower approximations can
be reconstructed from this agreement alone.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tests

open Loss Observations Records

variable {X Y Z I : Type*} {x y z : X} {s t r : Setoid X} {A D H : Set X}
  {u v w : Loss (Set X)} {f : X → Y} {g : X → Z}

def same (u : Loss (Set X)) : Setoid X :=
  ⟨fun x y => ∀ A, u.Keeps A → (x ∈ A ↔ y ∈ A),
    fun _ _ _ => Iff.rfl, fun k A t => (k A t).symm,
    fun k l A t => (k A t).trans (l A t)⟩

def expand (s : Setoid X) (A : Set X) := {x | ∃ y, s x y ∧ y ∈ A}

theorem expand_contains (s : Setoid X) (A : Set X) : A ⊆ expand s A :=
  fun x h => ⟨x,s.refl x,h⟩

theorem expand_keeps :
    expand s A = A ↔ s ≤ questionOf A := by
  constructor
  · intro h
    have k {x y} (l : s x y) (t : y ∈ A) : x ∈ A :=
      (show expand s A ⊆ A from h.le) ⟨y,l,t⟩
    exact Setoid.le_def.mpr fun {_ _} l => (asks _ _ _).mpr ⟨k (s.symm l),k l⟩
  intro h
  refine Set.Subset.antisymm ?_ (expand_contains _ _)
  rintro x ⟨y,k,t⟩
  exact ((asks _ _ _).mp (h k)).mpr t

theorem expand_law (s : Setoid X) : Language (expand s) := by
  refine ⟨expand_contains s,?_,?_,?_⟩
  · rintro A B l x ⟨y,k,t⟩
    exact ⟨y,k,l t⟩
  · intro A
    refine Set.Subset.antisymm ?_ (expand_contains _ _)
    rintro x ⟨y,k,z,l,t⟩
    exact ⟨z,s.trans k l,t⟩
  intro A h
  exact expand_keeps.mpr (Setoid.le_def.mpr fun {_ _} k =>
    (asks _ _ _).mpr (not_congr ((asks _ _ _).mp (expand_keeps.mp h k))))

def byRelation (s : Setoid X) : Loss (Set X) := ⟨_,expand_law s⟩

theorem retained : (byRelation s).Keeps A ↔ s ≤ questionOf A := expand_keeps

theorem same_relation (s : Setoid X) : same (byRelation s) = s := by
  apply Setoid.ext
  intro x y
  exact ⟨fun h => (h _ (retained.mpr (recognizes s x))).mp (s.refl _),
    fun h _ k => (asks _ _ _).mp (retained.mp k h)⟩

theorem same_point : same u x y ↔ x ∈ u.may {y} := by
  refine ⟨fun h => (h _ (u.keeps_may _)).mpr (u.above _ (Set.mem_singleton y)),
    fun h A k => ?_⟩
  have l (S : Set X) (a : u.Keeps S) (t : y ∈ S) : x ∈ S :=
    (show u.may {y} ⊆ S from a.le.mpr (Set.singleton_subset_iff.mpr t)) h
  exact ⟨fun t => by_contra fun b => l _ k.neg b t,l A k⟩

theorem occurrence : x ∈ u.may A ↔ ∃ y, same u x y ∧ y ∈ A := by
  constructor
  · intro h
    by_contra b
    have l : A ⊆ (u.may {x})ᶜ := fun y k t =>
      b ⟨y,(same u).symm (same_point.mpr t),k⟩
    have q : u.may A ⊆ (u.may {x})ᶜ := (u.keeps_may _).neg.le.mpr l
    exact q h (u.above _ (Set.mem_singleton _))
  rintro ⟨y,k,t⟩
  exact (k _ (u.keeps_may _)).mpr (u.above _ t)

theorem restore (u : Loss (Set X)) : byRelation (same u) = u :=
  Loss.ext fun _ => Set.ext fun _ => occurrence.symm

theorem by_relation_order : byRelation s ≤ byRelation t ↔ s ≤ t := by
  constructor
  · intro l
    apply Setoid.le_def.mpr
    intro x y h
    rw [← same_relation t]
    exact fun A k => (asks _ _ _).mp (retained.mp (weaker.mp l _ k) h)
  intro l
  exact weaker.mpr fun _ k => retained.mpr (l.trans (retained.mp k))

def languages (X : Type*) : Setoid X ≃o Loss (Set X) where
  toFun := byRelation
  invFun := same
  left_inv := same_relation
  right_inv := restore
  map_rel_iff' := by intro s t; exact by_relation_order

theorem same_order : same u ≤ same v ↔ u ≤ v := (languages X).symm.le_iff_le

theorem expressed : u.Keeps A ↔ same u ≤ questionOf A := by
  rw [← retained,restore]

theorem necessary : x ∈ u.must A ↔ ∀ y, same u x y → y ∈ A := by
  rw [must,Set.mem_compl_iff,occurrence]
  exact ⟨fun h y t => by_contra fun k => h ⟨y,t,k⟩,fun h ⟨y,t,k⟩ => k (h y t)⟩

#print axioms expand_keeps
#print axioms expand_law
#print axioms same_relation
#print axioms same_point
#print axioms occurrence
#print axioms restore
#print axioms languages
#print axioms same_order
#print axioms expressed
#print axioms necessary

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
