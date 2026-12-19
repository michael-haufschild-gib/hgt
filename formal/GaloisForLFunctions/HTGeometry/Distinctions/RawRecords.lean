import GaloisForLFunctions.HTGeometry.Distinctions.Origins

/-!
# Starting with one arbitrary family of subsets

A family of records is the only input. There is no prescribed
collection of allowed readings or of independent parts. We
determine the portions on which all patterns occur, and those
on which all patterns occur with one common exterior.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

/-- The record restricted to its answer at a single place. -/
abbrev entry (i : I) := questionOf {S : Set I | i ∈ S}

theorem small (i : A) : Narrow (entry (I := I) i.val) := narrow_question _

theorem entry_at : entry i S T ↔ (i ∈ S ↔ i ∈ T) := asks _ _ _

theorem match_iff : T ∈ block entry A S ↔ ∀ i ∈ A, (i ∈ T ↔ i ∈ S) :=
  ⟨fun v _ k => (entry_at.mp (v _ k)).symm,fun v _ k => entry_at.mpr (v _ k).symm⟩

theorem match_toggle : T ∈ block entry Aᶜ S ↔ toggle T S ⊆ A := by
  rw [match_iff]
  exact ⟨fun g i m => by_contra fun n => m (g i n),
    fun g _ z => by_contra fun n => z (g n)⟩

def shattered (C : Set (Set I)) :=
  {A | ∀ S, ∃ T ∈ C, T ∈ block entry A S}

def fixedOutside (C : Set (Set I)) :=
  {A | ∃ S, block entry Aᶜ S ⊆ C}

theorem downward (a : A ∈ shattered C) (l : B ⊆ A) : B ∈ shattered C := by
  intro S
  obtain ⟨T,t,q⟩ := a S
  exact ⟨T,t,fun _ k => q _ (l k)⟩

theorem fixed_downward (a : A ∈ fixedOutside C) (l : B ⊆ A) : B ∈ fixedOutside C := by
  obtain ⟨S,k⟩ := a
  exact ⟨S,fun _ t => k (match_toggle.mpr ((match_toggle.mp t).trans l))⟩

theorem opposite : A ∈ fixedOutside C ↔ Aᶜ ∉ shattered Cᶜ := by
  constructor
  · rintro ⟨S,q⟩ g
    obtain ⟨T,t,v⟩ := g S
    exact t (q v)
  intro k
  by_contra p
  apply k
  intro S
  exact by_contra fun m => p ⟨S,fun T b => by_contra fun n => m ⟨T,n,b⟩⟩

def patch (A S T : Set I) := (S \ A) ∪ (T ∩ A)

theorem patch_in (A S T : Set I) : patch A S T ∈ block entry A T := by
  refine match_iff.mpr fun i k => ?_
  simp [patch,k]

theorem patch_out (A S T : Set I) : patch A S T ∈ block entry Aᶜ S := by
  intro i k
  apply entry_at.mpr
  have n : i ∉ A := k
  simp [patch,n]

theorem fixed_shatters : fixedOutside C ⊆ shattered C := by
  rintro A ⟨S,q⟩ T
  exact ⟨_,q (patch_out _ _ T),patch_in _ _ _⟩

theorem trace_iff : A ∈ shattered C ↔ Function.Surjective (trace (C := C) A) := by
  constructor
  · intro a D
    obtain ⟨T,t,g⟩ := a (Subtype.val '' D)
    refine ⟨⟨T,t⟩,Set.ext fun i => (match_iff.mp g i.val i.property).trans ?_⟩
    exact ⟨fun ⟨_,w,e⟩ => (Subtype.ext e) ▸ w,fun w => ⟨_,w,rfl⟩⟩
  intro a S
  obtain ⟨T,g⟩ := a {j | j.val ∈ S}
  exact ⟨_,T.property,match_iff.mpr fun i k => Set.ext_iff.mp g ⟨i,k⟩⟩

theorem free_iff : Free C A ↔ A ∈ C ∧ A.Nonempty ∧ A ∈ shattered C := by
  rw [trace_iff]
  exact Iff.rfl

theorem blank (A S : Set I) :
    pattern entry A ∅ S = {j | j.val ∈ S} := by
  ext j
  change (¬entry j.val ∅ S) ↔ j.val ∈ S
  rw [entry_at]; simp

theorem shatter_iff_blank : A ∈ shattered C ↔
    ∀ D : Set A, ∃ T ∈ C, pattern entry A ∅ T = D := by
  rw [trace_iff]
  constructor
  · intro h D
    obtain ⟨T,t⟩ := h D
    exact ⟨T.val,T.property,(blank _ _).trans t⟩
  intro h D
  obtain ⟨T,t,rfl⟩ := h D
  exact ⟨⟨T,t⟩,(blank _ _).symm⟩

theorem at_anchor (U : Set A) (S : Set I) :
    pattern entry A S (toggle S (Subtype.val '' U)) = U := by
  ext i
  change (¬entry i.val S _) ↔ _
  rw [entry_at,mem_toggle]
  have u : i.val ∈ Subtype.val '' U ↔ i ∈ U :=
    ⟨fun ⟨_,w,e⟩ => (Subtype.ext e) ▸ w,fun w => ⟨_,w,rfl⟩⟩
  rw [u]
  tauto

#print axioms downward
#print axioms opposite
#print axioms fixed_shatters
#print axioms trace_iff
#print axioms free_iff
#print axioms shatter_iff_blank
#print axioms at_anchor

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
