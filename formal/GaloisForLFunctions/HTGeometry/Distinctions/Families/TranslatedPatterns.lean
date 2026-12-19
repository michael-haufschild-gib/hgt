import GaloisForLFunctions.HTGeometry.Distinctions.Families.PrivateGenerators
import Mathlib.Tactic.Abel

/-!
# Frankl's bound for all unions of translates

Reindex all translates around any prescribed column. A symmetric table
with a loop at that column results. The equality case is a coset and the
excess is exponential in the pattern size for unique nonzero differences.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I : Type*} [AddCommGroup I] {P : Set I} {a j : I}

/-- The translate by the negative of x. -/
def translate (P : Set I) (x : I) := {y | x + y ∈ P}

/-- All unions of translates, including the empty union. -/
def orbitUnions (P : Set I) := generated (translate P)

/-- A symmetric indexing with a loop at j whenever a belongs to P. -/
def centredTable (P : Set I) (a j x : I) := translate P (x + (a - j - j))

theorem orbit_closed (P : Set I) : UnionClosed (orbitUnions P) :=
  generated_closed _

theorem translated_count (P : Set I) (x : I) : (translate P x).ncard = P.ncard := by
  refine Set.ncard_congr (fun y _ => x + y) (fun _ h => h)
    (fun _ _ _ _ e => add_left_cancel e) ?_
  intro y p
  have e : x + (y - x) = y := by abel
  exact ⟨y - x,show x + (y - x) ∈ P from e.symm ▸ p,e⟩

theorem centred_unions (P : Set I) (a j : I) :
    generated (centredTable P a j) = orbitUnions P := by
  refine Set.ext fun S => ⟨fun s x p => ?_,fun s x p => ?_⟩
  · obtain ⟨y,m,q⟩ := s x p
    exact ⟨y + (a - j - j),m,q⟩
  obtain ⟨y,m,q⟩ := s x p
  refine ⟨y - (a - j - j),?_⟩
  rw [centredTable,sub_add_cancel]
  exact ⟨m,q⟩

theorem centred_symmetric (P : Set I) (a j : I) : SymmetricTable (centredTable P a j) := by
  intro x y
  change x + (a - j - j) + y ∈ P ↔ y + (a - j - j) + x ∈ P
  rw [show x + (a - j - j) + y = y + (a - j - j) + x by abel]

theorem centred_loop (m : a ∈ P) (j : I) : j ∈ centredTable P a j j := by
  change j + (a - j - j) + j ∈ P
  rwa [show j + (a - j - j) + j = a by abel]

/-- Closure under the ternary group operation characterizes a coset. -/
theorem coset_iff (m : P.Nonempty) :
    (∃ H : AddSubgroup I, ∃ a : I, ∀ x, x ∈ P ↔ x - a ∈ H) ↔
      ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, b - a + c ∈ P := by
  constructor
  · rintro ⟨H,t,e⟩ a p b q c r
    rw [e,show b - a + c - t = (b - t) - (a - t) + (c - t) by abel]
    exact H.add_mem (H.sub_mem ((e _).mp q) ((e _).mp p)) ((e _).mp r)
  intro h
  obtain ⟨a,p⟩ := m
  let H : AddSubgroup I :=
    { carrier := {x | x + a ∈ P}
      zero_mem' := by
        change (0 : I) + a ∈ P
        rwa [zero_add]
      add_mem' := by
        intro x y b c
        change x + y + a ∈ P
        rw [show x + y + a = (x + a) - a + (y + a) by abel]
        exact h a p _ b _ c
      neg_mem' := by
        intro x b
        change -x + a ∈ P
        rw [show -x + a = a - (x + a) + a by abel]
        exact h _ b a p a p }
  exact ⟨H,a,fun x => by
    change x ∈ P ↔ x - a + a ∈ P
    rw [sub_add_cancel]⟩

variable [Finite I]

theorem abundant_translates (m : P.Nonempty) (j : I) : Abundant (orbitUnions P) j := by
  obtain ⟨a,p⟩ := m
  rw [← centred_unions P a j]
  exact (centred_symmetric P a j).abundant (centred_loop p j)

/-- Equality at just one column characterizes the cosets. -/
theorem translates_half_iff (m : P.Nonempty) (j : I) :
    2 * frequency (orbitUnions P) j = (orbitUnions P).ncard ↔
      ∃ H : AddSubgroup I, ∃ t : I, ∀ x, x ∈ P ↔ x - t ∈ H := by
  rw [coset_iff m]
  constructor
  · intro e a p b q c r
    rw [← centred_unions P a j] at e
    have z := ((centred_symmetric P a j).half_iff (centred_loop p j)).mp e
    have f (x) (v : x ∈ P) : x - a + j ∈ centredTable P a j j := by
      change j + (a - j - j) + (x - a + j) ∈ P
      rwa [show j + (a - j - j) + (x - a + j) = x by abel]
    have t : b - a + j + (a - j - j) + (c - a + j) ∈ P := z _ (f b q) (f c r)
    rwa [show b - a + j + (a - j - j) + (c - a + j) = b - a + c by abel] at t
  intro d
  obtain ⟨a,p⟩ := m
  rw [← centred_unions P a j]
  apply ((centred_symmetric P a j).half_iff (centred_loop p j)).mpr
  intro x q y r
  change x + (a - j - j) + y ∈ P
  rw [show x + (a - j - j) + y =
    (j + (a - j - j) + x) - a + (j + (a - j - j) + y) by abel]
  exact d a p _ q _ r

/-- Nonzero ordered differences of the pattern have unique representations. -/
def UniqueDifferences (P : Set I) :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, a - b = c - d → a ≠ b → a = c

omit [Finite I] in
private theorem thin_translates (u : UniqueDifferences P) {x y z : I}
    (p : j ∈ translate P x) (q : j ∈ translate P y) (r : z ∈ translate P x)
    (t : z ∈ translate P y) (n : z ≠ j) : x = y := by
  have e := u (x + z) r (x + j) p (y + z) t (y + j) q (by abel)
    (fun v => n (add_left_cancel v))
  exact add_right_cancel e

/-- Every other translate through j supplies an independent choice.
Their nonempty subunions give an exponential lower bound on the excess. -/
theorem translates_excess (m : P.Nonempty) (u : UniqueDifferences P) (j : I) :
    (orbitUnions P).ncard + 2 ^ (P.ncard - 1) ≤
      2 * frequency (orbitUnions P) j + 1 := by
  by_cases r : 1 < P.ncard
  · obtain ⟨a,p⟩ := m
    let G := centredTable P a j
    have h : SymmetricTable G := centred_symmetric P a j
    have c (x) : (G x).ncard = P.ncard := translated_count _ _
    have wide (x) (_ : x ∈ G j) : ∃ z ∈ G x, z ≠ j := by
      have b : 1 < (G x).ncard := by rw [c]; exact r
      obtain ⟨v,s,w,t,n⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp b
      by_cases e : v = j
      · exact ⟨w,t,fun f => n (e.trans f.symm)⟩
      exact ⟨v,s,e⟩
    have t : (generated G).ncard + 2 ^ ((G j).ncard - 1) ≤
        2 * frequency (generated G) j + 1 :=
      h.linear_bound (centred_loop p j) wide fun x b y d _ l k n =>
        add_right_cancel (thin_translates u ((h j x).mp b) ((h j y).mp d) l k n)
    rw [c,show generated G = orbitUnions P from centred_unions P a j] at t
    exact t
  rw [show P.ncard - 1 = 0 by omega,pow_zero]
  exact Nat.add_le_add_right (abundant_translates m j) _

#print axioms orbit_closed
#print axioms translated_count
#print axioms centred_unions
#print axioms centred_symmetric
#print axioms centred_loop
#print axioms coset_iff
#print axioms abundant_translates
#print axioms translates_half_iff
#print axioms translates_excess

end GaloisForLFunctions.HTGeometry.Distinctions.Families
