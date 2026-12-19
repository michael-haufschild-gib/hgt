import GaloisForLFunctions.HTGeometry.Distinctions.OneInputOneOutput

/-!
# All actions of the one-bit experiment

Each allowed sample change is an arbitrary choice of representatives of the images under a single permutation preserving the bit. The permutation is unique.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

open Incomplete

/-- Indistinguishable as transformations, even in arbitrary contexts. -/
def Same (M : Set (Set X)) (F G : Set X → Set X) :=
  ∀ S, profile M (F S) = profile M (G S)

/-- Agreement with the action induced by an item map. -/
def Acts (M : Set (Set X)) (F : Set X → Set X) (p : X → X) :=
  Same M F (Set.image p)

theorem Same.replace (g : Complete M) (e : Same M F G) (A : Set (Set X)) :
    profile M (⋃₀ (F '' A)) = profile M (⋃₀ (G '' A)) := by
  apply g.stable
  rw [Set.image_image,Set.image_image]
  exact congrArg (fun u => u '' A) (funext e)

theorem Same.allowed (g : Complete M) (e : Same M F G) (h : Permitted M G) : Permitted M F :=
  fun A => (same_mark (e.replace g A)).trans (h A)

theorem spread (p : X → X) (A : Set (Set X)) :
    ⋃₀ (Set.image p '' A) = p '' ⋃₀ A := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨_,⟨S,t,rfl⟩,y,u,rfl⟩
    exact ⟨y,⟨S,t,u⟩,rfl⟩
  rintro ⟨y,⟨S,t,u⟩,rfl⟩
  exact ⟨_,⟨S,t,rfl⟩,y,u,rfl⟩

theorem ordinary : Permitted M (Set.image p) ↔ Keeps M p :=
  ⟨fun h => h.single,fun h A => by rw [spread,h]⟩

theorem Acts.allowed (g : Complete M) (e : Acts M F p) (h : Keeps M p) :
    Permitted M F := Same.allowed g e (ordinary.mpr h)

theorem Acts.keeps (e : Acts M F p) (h : Permitted M F) : Keeps M p :=
  fun S => (same_mark (e S)).symm.trans (h.single S)

theorem Acts.one (s : Simple M) (a : Acts M F p) (x : X) : F {x} = {p x} :=
  s _ _ (by simpa only [Set.image_singleton] using a {x})

theorem Acts.unique (s : Simple M) (a : Acts M F p) (b : Acts M F q) : p = q :=
  funext fun x => Set.singleton_injective ((a.one s x).symm.trans (b.one s x))

theorem atoms (S : Set X) : ⋃₀ ((fun x => ({x} : Set X)) '' S) = S := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨_,⟨y,v,rfl⟩,rfl⟩
    exact v
  exact fun v => ⟨_,⟨x,v,rfl⟩,rfl⟩

theorem Permitted.from_points (h : Permitted M F) (c : Covers M F)
    (e : ∀ x, F {x} = {p x}) : Acts M F p := by
  intro S
  have k := h.unions c ((fun x => ({x} : Set X)) '' S)
  rw [atoms,Set.image_image,show (fun x => F {x}) = (fun x => ({p x} : Set X)) from funext e,
    ← Set.image_image (fun x => ({x} : Set X)) p,atoms] at k
  exact k

/-- A complete description of permitted changes, including the freedom
on samples which are indistinguishable in every context. -/
theorem representation (k : Few M) (s : Simple M) :
    Permitted M F ↔ ∃! p : Equiv.Perm X, Keeps M p ∧ Acts M F p := by
  constructor
  · intro h
    obtain ⟨p,b⟩ := h.points k s
    have t := h.from_points (h.covers k) b
    exact ⟨p,⟨t.keeps h,t⟩,fun q v => Equiv.ext fun x => congrFun (v.2.unique s t) x⟩
  rintro ⟨p,⟨b,t⟩,_⟩
  haveI := s.finite k
  exact t.allowed (finite_complete M) b

#print axioms Same.replace
#print axioms Same.allowed
#print axioms spread
#print axioms ordinary
#print axioms Acts.allowed
#print axioms Acts.keeps
#print axioms Acts.one
#print axioms Acts.unique
#print axioms atoms
#print axioms Permitted.from_points
#print axioms representation

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
