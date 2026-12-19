import GaloisForLFunctions.HTGeometry.Distinctions.FutureOfOneItem

/-!
# The exact algebra of the first changes

A nonidentity change with ab = b fixes the entire image of b.
This image has to lie outside the moving set. Thus every
change satisfies cb = b. This is the entire obstruction to
realization, including for noninvertible actions.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

variable {G : Type*} [Monoid G] {a b : G}

variable {S : Set X} {ρ : G → X → X}

/-- Any right factor absorbed by one nonidentity left multiplier
is a right zero of the monoid. -/
def Absorption (G : Type*) [Monoid G] :=
  ∀ a b : G, a ≠ 1 → a * b = b → ∀ c, c * b = b

/-- The entire action on a single minimal moved set. -/
def Presents (G : Type*) [Monoid G] (H : Set (Set X)) (S : Set X) (ρ : G → X → X) :=
  Site H S ∧ Function.Injective ρ ∧ ρ 1 = id ∧
    (∀ a b, ρ (a * b) = ρ a ∘ ρ b) ∧
    ∀ f, Within H S f ↔ ∃ a, f = ρ a

theorem Presents.within (t : Presents G H S ρ) (a : G) : Within H S (ρ a) :=
  (t.2.2.2.2 _).mpr ⟨a,rfl⟩

theorem Presents.ne (t : Presents G H S ρ) (h : a ≠ 1) : ρ a ≠ id :=
  fun e => h (t.2.1 (e.trans t.2.2.1.symm))

theorem Presents.first (t : Presents G H S ρ) (h : a ≠ 1) : FirstMove H (ρ a) :=
  t.1.first (t.within _) (t.ne h)

theorem Presents.absorption (t : Presents G H S ρ) : Absorption G := by
  intro a b h e c
  apply t.2.1
  rw [t.2.2.2.1]
  funext x
  apply (t.within c).outside
  intro m
  apply t.ne h
  apply t.1.fixed (t.within a) m
  exact congrFun ((t.2.2.2.1 a b).symm.trans (congrArg ρ e)) x

theorem Presents.nontrivial (t : Presents G H S ρ) : ∃ a : G, a ≠ 1 := by
  obtain ⟨f,k,l⟩ := t.1
  obtain ⟨a,rfl⟩ := (t.2.2.2.2 f).mp ⟨k.1,l.le⟩
  exact ⟨a,fun e => k.2.1 ((congrArg ρ e).trans t.2.2.1)⟩

def commonPart (G : Type*) [Monoid G] :=
  {p : Carrier G | ∃ a : G, regular a p ≠ p}

theorem common_le (G : Type*) [Monoid G] : commonPart G ⊆ activePart G := by
  rintro p ⟨a,m⟩
  exact (local_classification.mpr ⟨a,rfl,fun _ e => regular_faithful e.symm⟩).2 m

theorem Absorption.exact (k : Absorption G) (h : a ≠ 1) :
    moved (regular a) = commonPart G := by
  refine Set.Subset.antisymm (fun _ t => ⟨a,t⟩) ?_
  rintro (⟨x,y⟩|i) ⟨b,m⟩
  · intro t
    have e : a * y = y := congrArg Prod.snd (Sum.inl.inj t)
    apply m
    change (Sum.inl (x,b * y) : Carrier G) = Sum.inl (x,y)
    rw [k _ _ h e b]
  exact (m rfl).elim

theorem common_iff {F : Carrier G → Carrier G} :
    Within (regularTable G) (commonPart G) F ↔ ∃ a, F = regular a := by
  refine ⟨fun p => (local_classification.mp ⟨p.1,p.2.trans (common_le _)⟩).exists,?_⟩
  rintro ⟨a,rfl⟩
  exact ⟨regular_allowed _,fun _ m => ⟨a,m⟩⟩

theorem Absorption.realizes (k : Absorption G) (n : ∃ a : G, a ≠ 1) :
    Presents G (regularTable G) (commonPart G) regular := by
  refine ⟨recognition.mpr ⟨?_,?_⟩,regular_faithful,regular_one,regular_mul,
    fun _ => common_iff⟩
  · obtain ⟨a,t⟩ := n
    exact ⟨_,common_iff.mpr ⟨a,rfl⟩,fun e => t (regular_faithful (e.trans regular_one.symm))⟩
  intro F p x m t
  obtain ⟨a,rfl⟩ := common_iff.mp p
  by_cases e : a = 1
  · rw [e,regular_one]
  exact ((show x ∈ moved (regular a) from (k.exact e).ge m) t).elim

theorem characterization (G : Type*) [Monoid G] :
    (∃ H : Set (Set (Carrier G)), ∃ S ρ, Separates H ∧ Presents G H S ρ)
      ↔ (∃ a : G, a ≠ 1) ∧ Absorption G := by
  refine ⟨fun ⟨_,_,_,_,t⟩ => ⟨t.nontrivial,t.absorption⟩,fun ⟨n,k⟩ => ?_⟩
  exact ⟨_,_,_,table_separates (mult_closed G),k.realizes n⟩

#print axioms Presents.first
#print axioms Presents.absorption
#print axioms Presents.nontrivial
#print axioms Absorption.exact
#print axioms Absorption.realizes
#print axioms characterization

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
