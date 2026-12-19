import GaloisForLFunctions.HTGeometry.Distinctions.AllSymmetriesOfTheOrder

/-!
# What one bit says about multivalued changes

Only the mark on ordinary samples has to be tested. Every symmetry of the observable order can be realized on the original inputs with set-valued outputs.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

variable {g : Complete M} {e f : Equiv.Perm (Closed M)} {R W : Closed M}

variable {u v w : X → Set X} {I : Type*} {N : Set (Set Y)} {r : Y → Set X}

/-- All outputs of a sample. Each input may have any set of possible
outputs, including none. -/
def out (r : Y → Set X) (S : Set Y) := ⋃₀ (r '' S)

theorem out_mem {S : Set Y} : x ∈ out r S ↔ ∃ y ∈ S, x ∈ r y := by
  constructor
  · rintro ⟨_,⟨y,t,rfl⟩,m⟩
    exact ⟨y,t,m⟩
  rintro ⟨y,t,m⟩
  exact ⟨_,⟨y,t,rfl⟩,m⟩

theorem out_one (r : Y → Set X) (y : Y) : out r {y} = r y := by
  rw [out,Set.image_singleton,Set.sUnion_singleton]

theorem out_total (r : Y → Set X) (A : Set (Set Y)) :
    out r (⋃₀ A) = ⋃₀ (out r '' A) := by
  apply Set.ext
  intro x
  constructor
  · intro h
    obtain ⟨y,⟨S,t,a⟩,m⟩ := out_mem.mp h
    exact ⟨_,⟨S,t,rfl⟩,out_mem.mpr ⟨y,a,m⟩⟩
  rintro ⟨_,⟨S,t,rfl⟩,h⟩
  obtain ⟨y,a,m⟩ := out_mem.mp h
  exact out_mem.mpr ⟨y,⟨S,t,a⟩,m⟩

theorem out_union (r : Y → Set X) (U V : Set Y) :
    out r (U ∪ V) = out r U ∪ out r V := by
  simpa only [Set.sUnion_pair,Set.image_insert_eq,Set.image_singleton] using out_total r {U,V}

theorem out_maps (r : Y → Set X) (a : I → Y) (S : Set I) :
    out r (a '' S) = out (r ∘ a) S := by
  rw [out,out,Set.image_comp]

theorem out_ordinary (a : Y → X) (S : Set Y) : out (fun y => {a y}) S = a '' S := by
  rw [out,← Set.image_image (fun x => ({x} : Set X)) a,atoms]

/-- A change at items can be tested on the original bit alone. -/
def Possible (M : Set (Set X)) (u : X → Set X) :=
  ∀ S, out u S ∈ M ↔ S ∈ M

theorem possible_iff : Possible M u ↔ Permitted M (out u) :=
  ⟨fun h A => by rw [← out_total,h],fun h => h.single⟩

theorem out_induced (g : Complete M) (h : Symmetry M e)
    (l : ∀ x, close g (u x) = e (close g {x})) :
    Induces g (out u) e := by
  intro S
  have b := (lift_acts g e).pooled h ((fun x => ({x} : Set X)) '' S)
  rw [atoms] at b
  refine Eq.trans ((close_equal g).mpr (g.stable ?_)) b
  simp only [Set.image_image]
  exact congrArg (fun r => r '' S) (funext fun x => (close_equal g).mp
    ((l x).trans ((lift_acts g e _).symm)))

theorem lifts_to_items (g : Complete M) (h : Symmetry M e) :
    ∃ u, Possible M u ∧ Induces g (out u) e := by
  let u : X → Set X := fun x => lift g e {x}
  have l := out_induced (u := u) g h (fun x => lift_acts g e {x})
  exact ⟨u,possible_iff.mpr (l.permitted h),l⟩

#print axioms out_mem
#print axioms out_one
#print axioms out_total
#print axioms out_union
#print axioms out_maps
#print axioms out_ordinary
#print axioms possible_iff
#print axioms out_induced
#print axioms lifts_to_items

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
