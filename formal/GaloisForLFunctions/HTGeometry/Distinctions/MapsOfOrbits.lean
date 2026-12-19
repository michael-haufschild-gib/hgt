import GaloisForLFunctions.HTGeometry.Distinctions.TwoOrbitShapes
import GaloisForLFunctions.HTGeometry.Distinctions.ObservableQuotient

/-!
# All maps of systems of commuting involutions

The image of one state in each orbit determines a map respecting
the changes. That image is arbitrary subject only to retaining
every loop at the chosen state.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

variable {X I : Type*} {F : I → X → X} {A B D E : Set I} {i j : I}
  {f g : X → X} {P Q : Set X} {x y z : X}

variable {Y : Type*} {G : I → Y → Y} {q : X → Y}

theorem Respects.list (p : Respects F G A q) (v : Listing F D f) (d : D ⊆ A) :
    ∃ g, Listing G D g ∧ ∀ x, q (f x) = g (q x) := by
  induction v with
  | nil => exact ⟨_,.nil,fun _ => rfl⟩
  | @add i E g n _ ih =>
    obtain ⟨u,t,k⟩ := ih ((Set.subset_insert _ _).trans d)
    exact ⟨_,.add n t,fun x => (p _ (d (Or.inl rfl)) _).trans (congrArg (G i) (k x))⟩

theorem Respects.at_move (p : Respects F G A q) (g : CommutingInvolutions G A)
    (d : D ∈ parts A) (x : X) : q (move F D x) = move G D (q x) := by
  obtain ⟨u,t,k⟩ := p.list (listed _ d.1) d.2
  rw [← t.unique (listed _ d.1) g d.2,k]

theorem Respects.stable (p : Respects F G A q) (g : CommutingInvolutions G A) (x : X) :
    stabilizer F A x ⊆ stabilizer G A (q x) :=
  fun _ k => ⟨k.1,(p.at_move g k.1 _).symm.trans (congrArg q k.2)⟩

def types (F : I → X → X) (A : Set I) (u : orbits F A) := stabilizer F A (origin u)

def Admissible (F : I → X → X) (G : I → Y → Y) (A : Set I) (b : orbits F A → Y) :=
  ∀ u, types F A u ⊆ stabilizer G A (b u)

def extend (G : I → Y → Y) (b : orbits F A → Y) (x : X) :=
  move G (address F A x) (b (region F A x))

variable {b : orbits F A → Y}

theorem extend_at (h : CommutingInvolutions F A) (g : CommutingInvolutions G A)
    (t : Admissible F G A b) (u : orbits F A) (d : D ∈ parts A) :
    extend G b (move F D (origin u)) = move G D (b u) := by
  let y := move F D (origin u)
  have k : region F A y = u := (h.within d _).trans (region_origin u)
  obtain ⟨e,p⟩ := address_spec F A y
  rw [k] at p
  exact (congrArg (fun v => move G (address F A y) (b v)) k).trans
    ((g.equal e d _).mpr (t u ((h.equal e d _).mp p)))

theorem extend_origin (h : CommutingInvolutions F A) (g : CommutingInvolutions G A)
    (t : Admissible F G A b) (u : orbits F A) : extend G b (origin u) = b u := by
  have v := extend_at h g t u (parts_linear A).1
  rw [move_zero,move_zero] at v
  exact v

theorem on_origins (h : CommutingInvolutions F A) (g : CommutingInvolutions G A)
    (t : Admissible F G A b) : Respects F G A (extend G b) := by
  intro i a x
  let u := region F A x
  obtain ⟨d,e⟩ := address_spec F A x
  have m := extend_at h g t u ((parts_linear _).2 (part_one a) d)
  rw [h.combine (part_one a) d,move_one,Function.comp_apply,show move F (address F A x)
    (origin u) = x from e,g.combine (part_one a) d,move_one] at m
  exact m

theorem Respects.recovered (p : Respects F G A q) (g : CommutingInvolutions G A) :
    extend G (fun u : orbits F A => q (origin u)) = q := by
  funext x
  obtain ⟨a,e⟩ := address_spec F A x
  exact (p.at_move g a _).symm.trans (congrArg q e)

def all_maps (h : CommutingInvolutions F A) (g : CommutingInvolutions G A) :
    {q // Respects F G A q} ≃ {b // Admissible F G A b} where
  toFun q := ⟨fun u => q.val (origin u),fun _ => q.property.stable g _⟩
  invFun b := ⟨_,on_origins h g b.property⟩
  left_inv q := Subtype.ext (q.property.recovered g)
  right_inv b := Subtype.ext (funext fun u => extend_origin h g b.property u)

theorem respects_ext {p : X → Y} (g : CommutingInvolutions G A)
    (s : Respects F G A q) (t : Respects F G A p)
    (e : ∀ u : orbits F A, q (origin u) = p (origin u)) : q = p :=
  (s.recovered g).symm.trans ((congrArg (extend G) (funext e)).trans (t.recovered g))

#print axioms Respects.list
#print axioms Respects.at_move
#print axioms Respects.stable
#print axioms extend_at
#print axioms on_origins
#print axioms all_maps
#print axioms respects_ext

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
