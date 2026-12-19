import GaloisForLFunctions.HTGeometry.Distinctions.TheSubgroupPreservingPoints

/-!
# The point permutation from a two-copy observation

Equal singleton profiles allow a change of item names. As soon as distinct items have different profiles, the entire two-copy record of least point count specifies exactly one permutation.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

variable {N : Set (Set Y)} {a b : X → Y} {I J : Type*} {i j l : I} {r : Y → Set X}
  {g : Complete M} {d : Complete N} {e f : Equiv.Perm (Closed M)}
  {u v : X → Set X}

variable {K L : Set (Set (I × X))} {E D : I → Equiv.Perm (Closed M)}
  {z : Set (I × X) → Closed M}

variable {B C D' : Set (Set (Bool × X))}

open Incomplete

/-- Distinct items can be distinguished by adding context. -/
def Separate (M : Set (Set X)) := Function.Injective (point M)

/-- Use the first population's names to read the second one. -/
def project (p : X → X) : Bool × X → X
  | (false,x) => x
  | (true,x) => p x

def record (M : Set (Set X)) (p : X → X) :=
  {S | project p '' S ∈ M}

theorem Simple.separate (s : Simple M) : Separate M :=
  fun _ _ b => Set.singleton_injective (s _ _ b)

theorem project_left (p : X → X) (S : Set X) : project p '' (port false '' S) = S := by
  rw [← Set.image_comp]
  exact Set.image_id _

theorem project_right (p : X → X) (S : Set X) :
    project p '' (port true '' S) = p '' S := by
  rw [← Set.image_comp]
  rfl

theorem record_iff : Joint M (record M p) ↔ Keeps M p := by
  constructor
  · intro t S
    rw [← project_right p S]
    exact t true S
  rintro t (_|_) S <;> change project p '' _ ∈ M ↔ S ∈ M
  · rw [project_left]
  rw [project_right,t]

theorem record_point (M : Set (Set X)) (p : X → X) (z : Bool × X) :
    point (record M p) (port false (project p z)) = point (record M p) z := by
  apply profiles.mpr
  intro U
  change project p '' _ ∈ M ↔ project p '' _ ∈ M
  rw [Set.image_union,Set.image_union,Set.image_singleton,Set.image_singleton]
  rfl

theorem record_minimum [Finite X] (h : Keeps M p) : MinimumPoints M (record M p) := by
  have l := record_iff.mpr h
  have a : AllPoints (record M p) (port false) := fun z => ⟨_,record_point M p z⟩
  exact (point_minimum false).mpr ⟨l,a.count (l false) (finite_complete _)⟩

theorem record_unique (s : Separate M) (l : record M p = record M q) : p = q := by
  have a : Presents M (record M q) (port false) := by
    intro S
    change project q '' _ ∈ M ↔ _
    rw [project_left]
  funext x
  have h := record_point M p (port true x)
  rw [l] at h
  exact s (a.reflects_points _ _ (h.trans (record_point M q (port true x)).symm))

theorem record_of_points [Finite X] (h : Joint M B)
    (b : ∀ x, point B (port false (p x)) = point B (port true x)) :
    B = record M p := by
  have a (z : Bool × X) : point B (port false (project p z)) = point B z := by
    rcases z with ⟨_|_,x⟩
    · rfl
    exact b x
  apply Set.ext
  intro S
  let F := port false ∘ project p
  have t : profile B (F '' S) = profile B S := by
    have e : profile B '' ((fun z => ({F z} : Set (Bool × X))) '' S) =
        profile B '' ((fun z => ({z} : Set (Bool × X))) '' S) := by
      simp only [Set.image_image]
      exact congrArg (fun f => f '' S) (funext a)
    have w := (finite_complete B).stable e
    rwa [show ⋃₀ ((fun z => ({F z} : Set (Bool × X))) '' S) = F '' S from
      out_ordinary F S,atoms] at w
  have u := same_mark t
  unfold F at u
  rw [Set.image_comp,h false] at u
  exact u.symm

theorem MinimumPoints.presented [Finite X] (l : MinimumPoints M B) :
    ∃ p : X → X, Keeps M p ∧ B = record M p := by
  have a (x : X) := ((point_exhaustion false).mp l).2 false (port true x)
  choose p b using a
  have t := record_of_points l.1 b
  exact ⟨p,record_iff.mp (t ▸ l.1),t⟩

theorem simple_record [Finite X] (s : Separate M) :
    MinimumPoints M B ↔ ∃! p : Equiv.Perm X, Keeps M p ∧ B = record M p := by
  constructor
  · intro h
    obtain ⟨p,l,w⟩ := h.presented
    have b : Function.Injective p := by
      intro x y g
      have q := ordinary.mpr l
      exact s (q.reflects (by rw [Set.image_singleton,Set.image_singleton,g]))
    let e := Equiv.ofBijective _ b.bijective_of_finite
    exact ⟨e,⟨l,w⟩,fun r u => Equiv.ext fun x =>
      congrFun (record_unique s (u.2.symm.trans w)) x⟩
  rintro ⟨p,⟨l,rfl⟩,_⟩
  exact record_minimum l

#print axioms Simple.separate
#print axioms project_left
#print axioms project_right
#print axioms record_iff
#print axioms record_point
#print axioms record_minimum
#print axioms record_unique
#print axioms record_of_points
#print axioms MinimumPoints.presented
#print axioms simple_record

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
