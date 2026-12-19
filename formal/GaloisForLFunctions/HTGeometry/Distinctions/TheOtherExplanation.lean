import GaloisForLFunctions.HTGeometry.Distinctions.CompatibilityAtEveryResolution

/-!
# An exchange with no prescribed arity or compatibility

Only the original observation and the union of changed
places are retained. Minimal ambiguity is exactly joint
recovery by the corresponding elementary losses. The other
explanation is forced and reverses the replacement.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tests

open Loss Observations Records

variable {X Y Z I : Type*} {x y z : X} {s t r : Setoid X} {A D H : Set X}
  {u v w : Loss (Set X)} {f : X → Y} {g : X → Z}

variable {a b : Move f}

open UniformObservations.Exclusion

variable {U W : Set (Move f)}

theorem minimal_ambiguity (h : First f) :
    MinimalAmbiguity f (extent {a,b}) ↔ Recovers {erase a,erase b} :=
  h.free_iff.symm.trans (one_component h)

theorem family_from_unions (h : First f) :
    U ∈ alternatives (extent (f := f)) ↔
      U.Pairwise fun a b => Recovers {erase a,erase b} := by
  rw [compatibility,h.reconstruct]
  exact ⟨fun t _ i _ j n => (minimal_ambiguity h).mp (t i j n),
    fun t _ i _ j n => (minimal_ambiguity h).mpr (t i j n)⟩

theorem union_commutation (h : First f) :
    U ∈ alternatives (extent (f := f)) ↔
      ∀ a ∈ U, ∀ b ∈ U, Function.Commute a.turn b.turn := by
  rw [family_from_unions h]
  constructor
  · intro k a i b j
    rcases eq_or_ne a b with rfl|n
    · exact fun _ => rfl
    exact (commute_from_readings n).mpr (k i j n)
  exact fun k a i b j n => (commute_from_readings n).mp (k a i b j)

theorem forced_other (h : First f) :
    (∃! W, Flip f U W) ↔ ∃ a b, U = {a,b} ∧ Recovers {erase a,erase b} := by
  constructor
  · rintro ⟨W,t,_⟩
    obtain ⟨a,b,p,e⟩ := h.flip_exists.mp ⟨W,t⟩
    exact ⟨a,b,e,(one_component h).mp p⟩
  rintro ⟨a,b,rfl,p⟩
  obtain ⟨W,k⟩ := h.flip_exists.mpr ⟨a,b,(one_component h).mpr p,rfl⟩
  exact ⟨W,k,fun _ l => l.unique k⟩

theorem replacement (h : First f) :
    Flip f U W ↔ ∃ a b, U = {a,b} ∧ Recovers {erase a,erase b} ∧
      W = {c | c ∈ h.replaces.exchange s(a,b)} := by
  rw [h.flip_iff]
  simp only [one_component h]

#print axioms minimal_ambiguity
#print axioms family_from_unions
#print axioms union_commutation
#print axioms forced_other
#print axioms replacement

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
