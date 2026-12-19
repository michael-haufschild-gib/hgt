import GaloisForLFunctions.HTGeometry.Distinctions.TwoChangedReadings

/-!
# Substitution derived from any scale of answers

Every permitted deterministic transformation determines
one substitution on the decoded readings. Distinct
readings make the substitution unique. Separation gives
uniqueness in the opposite direction.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Samples

open Statements.Tests Statements.Tests.Collections

variable {X Y Z I J W : Type*} {x y : X} {a b c d : Z}
  {i j : I} {F : I → X → Z} {f g : X → Z}

variable {A B : Sample X Z} {U V : Set Z} {S : Set X}
  {T : Sample X Z → Set Z} {L : Set (Sample X Z) → Set (Sample X Z)}

variable {r : Set (Sample X Z) → W} {D E K : X → Set X} {p q v : X → X}

variable {i₁ i₂ i₃ i₄ : decoded r} {s t : decoded r → decoded r}

def switch (i j : I) : I → I := Equiv.swap i j

def Interprets (r : Set (Sample X Z) → W) (p : X → X) (s : decoded r → decoded r) :=
  ∀ i x, family r i (p x) = family r (s i) x

def Possible (r : Set (Sample X Z) → W) (s : decoded r → decoded r) :=
  ∀ x, ∃ y, ∀ i, family r i y = family r (s i) x

theorem possible :
    Possible r s ↔ ∃ p, Interprets r p s := by
  constructor
  · intro k
    choose p t using k
    exact ⟨p,fun _ x => t x _⟩
  exact fun ⟨p,t⟩ x => ⟨p x,fun i => t i x⟩

theorem Adequate.read_change (h : Adequate r) :
    Allows r (point p) ↔ ∃ s, Interprets r p s := by
  rw [h.allows_point]
  constructor
  · intro m
    have t (i) : ∃ j, ∀ x, family r i (p x) = family r j x := by
      obtain ⟨j,e⟩ := m i
      exact ⟨j,fun x => (congrFun e x).symm⟩
    choose s k using t
    exact ⟨s,k⟩
  exact fun ⟨s,k⟩ i => ⟨s i,funext fun x => (k i x).symm⟩

theorem Interprets.comp (a : Interprets r p s) (b : Interprets r q t) :
    Interprets r (p ∘ q) (t ∘ s) :=
  fun i x => (a i (q x)).trans (b (s i) x)

theorem Interprets.faithful (a : Interprets r p s) (b : Interprets r p t) : s = t :=
  funext fun i => Subtype.ext (funext fun x => (a i x).symm.trans (b i x))

theorem Interprets.unique (a : Interprets r p s) (b : Interprets r q s)
    (k : Faithful (family r)) : p = q :=
  funext fun x => k _ _ fun i => (a i x).trans (b i x).symm

theorem interpret_id (r : Set (Sample X Z) → W) : Interprets r id id := fun _ _ => rfl

theorem Interprets.id_iff (a : Interprets r p s) (k : Faithful (family r)) :
    p = id ↔ s = id := by
  constructor
  · rintro rfl
    exact a.faithful (interpret_id _)
  rintro rfl
  exact a.unique (interpret_id _) k

theorem interpret_switch :
    Interprets r p (switch i₁ i₂) ↔ Exchanges r (point p) i₁ i₂ := by
  refine ⟨fun t => ⟨fun _ => ⟨_,rfl⟩,?_⟩,fun t i x => t.2 x _ rfl i⟩
  intro x y m i
  cases (show y = p x from m)
  exact t i x

theorem Interprets.commute (a : Interprets r p s) (b : Interprets r q t)
    (k : Faithful (family r)) :
    p ∘ q = q ∘ p ↔ t ∘ s = s ∘ t :=
  ⟨fun h => (a.comp b).faithful (h.symm ▸ b.comp a),
    fun h => (a.comp b).unique (h.symm ▸ b.comp a) k⟩

#print axioms possible
#print axioms Adequate.read_change
#print axioms Interprets.comp
#print axioms Interprets.faithful
#print axioms Interprets.unique
#print axioms interpret_id
#print axioms Interprets.id_iff
#print axioms interpret_switch
#print axioms Interprets.commute

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
