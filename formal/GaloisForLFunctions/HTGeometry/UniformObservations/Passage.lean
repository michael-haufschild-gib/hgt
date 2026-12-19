import GaloisForLFunctions.HTGeometry.UniformObservations.Compatibility
import Mathlib.Data.Setoid.Basic

/-!
# The composition forced by maps of incidences

Consider every nonempty decision respecting changes of the three point sets
that preserve positive incidences. Even decisions using the whole diagram
must accept exactly the ordinary relational composite in common. One rejected
two-by-two diagram singles it out among these decisions. The diagonal and
associativity are conclusions. Reflexive symmetric idempotents are partitions.
-/

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Passage

universe u

abbrev Incidence (X Y : Type u) := X → Y → Prop

/-- A decision may inspect the entire pair of incidence tables. -/
abbrev Decision := (X Y Z : Type u) → Incidence X Y → Incidence Y Z → Incidence X Z

def Stable (D : Decision.{u}) : Prop :=
  ∀ {X Y Z X' Y' Z' : Type u}
    {A : Incidence X Y} {B : Incidence Y Z} {A' : Incidence X' Y'} {B' : Incidence Y' Z'}
    (f : X → X') (g : Y → Y') (k : Z → Z'),
    (∀ x y, A x y → A' (f x) (g y)) → (∀ y z, B y z → B' (g y) (k z)) →
    ∀ x z, D X Y Z A B x z → D X' Y' Z' A' B' (f x) (k z)

def Live (D : Decision.{u}) : Prop := ∃ X Y Z A B x z, D X Y Z A B x z

variable {X Y Z W : Type u}

/-- Only what survives every live stable decision. No gluing rule is specified. -/
def forced (A : Incidence X Y) (B : Incidence Y Z) : Incidence X Z :=
  fun x z => ∀ D : Decision.{u}, Stable D → Live D → D X Y Z A B x z

theorem forced_iff (A : Incidence X Y) (B : Incidence Y Z) (x : X) (z : Z) :
    forced A B x z ↔ ∃ y, A x y ∧ B y z := by
  constructor
  · intro all
    let path : Decision.{u} := fun _ _ _ R S a c => ∃ b, R a b ∧ S b c
    have keep : Stable path := by
      rintro _ _ _ _ _ _ _ _ _ _ f g k l r a c ⟨b, p, q⟩
      exact ⟨g b, l _ _ p, r _ _ q⟩
    have somePath : Live path :=
      ⟨PUnit, PUnit, PUnit, fun _ _ => True, fun _ _ => True,
        PUnit.unit, PUnit.unit, PUnit.unit, trivial, trivial⟩
    exact all path keep somePath
  · rintro ⟨y, a, b⟩ D keep ⟨U, V, W, R, S, u, w, d⟩
    exact keep (A' := A) (B' := B) (fun _ => x) (fun _ => y) (fun _ => z)
      (fun _ _ _ => a) (fun _ _ _ => b) u w d

theorem stable_forced : Stable.{u} (fun _ _ _ => forced) := by
  intro X Y Z U V W A B R S f g k l r x z h
  obtain ⟨y, a, b⟩ := (forced_iff A B x z).mp h
  exact (forced_iff R S _ _).mpr ⟨g y, l _ _ a, r _ _ b⟩

theorem live_forced : Live.{u} (fun _ _ _ => forced) := by
  refine ⟨PUnit, PUnit, PUnit, fun _ _ => True, fun _ _ => True, PUnit.unit, PUnit.unit, ?_⟩
  exact (forced_iff _ _ _ _).mpr ⟨PUnit.unit, trivial, trivial⟩

/-- An individually possible pair fails somewhere despite the presence of
other endpoints that accept both of its alternatives. -/
def Separates (D : Decision.{u}) : Prop :=
  ∃ (X Y Z : Type u) (A : Incidence X Y) (B : Incidence Y Z)
      (x : X) (z : Z) (a b : Y) (x' : X) (z' : Z),
    ¬ D X Y Z A B x z ∧ A x a ∧ B b z ∧ A x' a ∧ A x' b ∧ B a z' ∧ B b z'

theorem separates_forced : Separates.{u} (fun _ _ _ => forced) := by
  let T := ULift.{u} Bool
  let R : Incidence T T := fun x y => x.down = true ∨ y.down = false
  let S : Incidence T T := fun y z => z.down = true ∨ y.down = true
  refine ⟨T, T, T, R, S, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩,
    ?_, Or.inr rfl, Or.inr rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
  intro h
  obtain ⟨y, a, b⟩ := (forced_iff _ _ _ _).mp h
  exact Bool.false_ne_true ((a.resolve_left Bool.false_ne_true).symm.trans
    (b.resolve_left Bool.false_ne_true))

/-- The rejection above is the universal obstruction to a two-step path. -/
theorem decision_iff {D : Decision.{u}} (keep : Stable D) (live : Live D)
    (sep : Separates D) (A : Incidence X Y) (B : Incidence Y Z) (x : X) (z : Z) :
    D X Y Z A B x z ↔ forced A B x z := by
  classical
  refine ⟨fun yes => (forced_iff A B x z).mpr ?_, fun h => h D keep live⟩
  obtain ⟨U, V, W, R, S, u, w, a, b, u', w', no, ua, bw, la, lb, ra, rb⟩ := sep
  by_contra none
  let f : X → U := fun p => if p = x then u else u'
  let g : Y → V := fun y => if A x y then a else b
  let k : Z → W := fun q => if q = z then w else w'
  have l (p : X) (y : Y) (h : A p y) : R (f p) (g y) := by
    by_cases px : p = x
    · subst p
      simpa only [f, g, if_pos h, if_pos rfl] using ua
    · simp only [f, g, if_neg px]
      split
      · exact la
      · exact lb
  have r (y : Y) (q : Z) (h : B y q) : S (g y) (k q) := by
    by_cases qz : q = z
    · subst q
      have missing : ¬ A x y := fun ay => none ⟨y, ay, h⟩
      simpa only [g, k, if_neg missing, if_pos rfl] using bw
    · simp only [g, k, if_neg qz]
      split
      · exact ra
      · exact rb
  apply no
  simpa only [f, k, if_pos rfl] using keep f g k l r x z yes

theorem unique_decision :
    ∃! D : Decision.{u}, Stable D ∧ Live D ∧ Separates D := by
  refine ⟨fun _ _ _ => forced, ⟨stable_forced, live_forced, separates_forced⟩, ?_⟩
  rintro D ⟨s, l, b⟩
  funext X Y Z A B x z
  exact propext (decision_iff s l b A B x z)

/-- Joint testing at the interface gives the same law even when the decisions
above are allowed to depend on distant rows and columns. -/
theorem interface (A : Incidence X Y) (B : Incidence Y Z) (x : X) (z : Z) :
    forced A B x z ↔
      ∀ P : Compatibility.Rule.{u,0} Bool, Compatibility.Stable P →
        Compatibility.Live P → P Y (fun i y => if i then B y z else A x y) := by
  rw [← Compatibility.forced, forced_iff]
  constructor
  · rintro ⟨y, a, b⟩
    exact ⟨y, fun i => by cases i <;> assumption⟩
  · rintro ⟨y, h⟩
    exact ⟨y, h false, h true⟩

theorem associative (A : Incidence X Y) (B : Incidence Y Z) (C : Incidence Z W) :
    forced (forced A B) C = forced A (forced B C) := by
  funext x w
  simp only [forced_iff]
  apply propext
  exact ⟨fun ⟨z, ⟨y, a, b⟩, c⟩ => ⟨y, a, z, b, c⟩,
    fun ⟨y, a, z, b, c⟩ => ⟨z, ⟨y, a, b⟩, c⟩⟩

theorem units (A : Incidence X Y) : forced Eq A = A ∧ forced A Eq = A := by
  constructor <;> funext x y <;> simp [forced_iff]

theorem unique_unit (X : Type u) :
    ∃! E : Incidence X X, ∀ R : Incidence X X, forced E R = R ∧ forced R E = R := by
  refine ⟨Eq, units, fun E h => ?_⟩
  exact (units E).2.symm.trans (h Eq).1

/-- Observations can be recognized inside the recovered calculus. -/
theorem partitions (R : Incidence X X) :
    ((∀ x, R x x) ∧ (∀ x y, R x y → R y x) ∧ forced R R = R) ↔
      ∃ E : Setoid X, R = E.r := by
  constructor
  · rintro ⟨refl, sym, idem⟩
    have tr (x y z : X) (xy : R x y) (yz : R y z) : R x z := by
      have h := (forced_iff R R x z).mpr ⟨y, xy, yz⟩
      rwa [idem] at h
    exact ⟨⟨R, refl, fun h => sym _ _ h, fun a b => tr _ _ _ a b⟩, rfl⟩
  · rintro ⟨E, rfl⟩
    refine ⟨E.iseqv.refl, fun _ _ => E.iseqv.symm, ?_⟩
    funext x z
    apply propext
    rw [forced_iff]
    exact ⟨fun ⟨_, a, b⟩ => E.iseqv.trans a b, fun h => ⟨x, E.iseqv.refl x, h⟩⟩

#print axioms forced_iff
#print axioms unique_decision
#print axioms interface
#print axioms associative
#print axioms unique_unit
#print axioms partitions

end GaloisForLFunctions.HTGeometry.UniformObservations.Passage
