import GaloisForLFunctions.HTGeometry.Distinctions.LogicFromFibers

/-!
# Transporting the logic of answer fibres

Only equality of outputs within an observation matters. Both
the items and the observations may be permuted. No alignment
between answer types of different observations is required.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Answers

variable {X Y : Type*} {D : Set (Setoid X)} {E : Set (Setoid Y)} {R T : Setoid X}
  {x y : X} {e : X ≃ Y}

def shift (e : X ≃ Y) : Setoid X ≃o Setoid Y where
  toFun := Setoid.comap e.symm
  invFun := Setoid.comap e
  left_inv R := Setoid.ext fun x y => by
    change R (e.symm (e x)) (e.symm (e y)) ↔ R x y
    rw [e.symm_apply_apply,e.symm_apply_apply]
  right_inv R := Setoid.ext fun x y => by
    change R (e (e.symm x)) (e (e.symm y)) ↔ R x y
    rw [e.apply_symm_apply,e.apply_symm_apply]
  map_rel_iff' := by
    intro R T
    constructor
    · intro k
      apply Setoid.le_def.mpr
      intro x y
      have h : R (e.symm (e x)) (e.symm (e y)) → T (e.symm (e x)) (e.symm (e y)) :=
        fun t => Setoid.le_def.mp k (x := e x) (y := e y) t
      rwa [e.symm_apply_apply,e.symm_apply_apply] at h
    exact fun h => Setoid.le_def.mpr fun {_ _} l => h l

theorem shifted (e : X ≃ Y) (R : Setoid X) (x y : X) :
    shift e R (e x) (e y) ↔ R x y := by
  change R (e.symm (e x)) (e.symm (e y)) ↔ R x y
  rw [e.symm_apply_apply,e.symm_apply_apply]

def Preserves (e : X ≃ Y) (D : Set (Setoid X)) (E : Set (Setoid Y)) :=
  ∀ R, shift e R ∈ E ↔ R ∈ D

theorem isolated (e : X ≃ Y) (R : Setoid X) (x : X) :
    Isolated (shift e R) (e x) ↔ Isolated R x := by
  refine ⟨fun k y l => e.injective (k _ ((shifted e _ _ _).mpr l)),?_⟩
  intro k z
  obtain ⟨y,rfl⟩ := e.surjective z
  exact fun l => congrArg e (k _ ((shifted e _ _ _).mp l))

namespace Preserves

theorem symm (k : Preserves e D E) : Preserves e.symm E D := by
  intro R
  change (shift e).symm R ∈ D ↔ R ∈ E
  rw [← k,(shift e).apply_symm_apply]

theorem zero (k : Preserves e D E) (x : X) : Zero E (e x) ↔ Zero D x := by
  refine ⟨fun t R h => (isolated e R x).mp (t _ ((k _).mpr h)),?_⟩
  intro t R
  obtain ⟨T,rfl⟩ := (shift e).surjective R
  rw [k,isolated]
  exact t _

theorem below (k : Preserves e D E) (x y : X) : Below E (e x) (e y) ↔ Below D x y := by
  refine ⟨fun t R h l => (isolated e R x).mp (t _ ((k _).mpr h)
    ((isolated e R y).mpr l)),?_⟩
  intro t R
  obtain ⟨T,rfl⟩ := (shift e).surjective R
  rw [k,isolated,isolated]
  exact t _

theorem largest (k : Preserves e D E) (h : Largest D x R) : Largest E (e x) (shift e R) := by
  refine ⟨(k _).mpr h.1,(isolated e _ _).mpr h.2.1,?_⟩
  intro T
  obtain ⟨S,rfl⟩ := (shift e).surjective T
  rw [k,isolated,(shift e).le_iff_le]
  exact h.2.2 _

theorem marker (k : Preserves e D E) (h : Marker D R x) : Marker E (shift e R) (e x) := by
  refine ⟨mt (k.zero x).mp h.1,?_⟩
  intro z
  obtain ⟨y,rfl⟩ := e.surjective z
  rw [isolated,k.below,k.zero]
  exact h.2 _

theorem cone (k : Preserves e D E) {L : Set X} (h : Cone D L) : Cone E (e '' L) := by
  obtain ⟨x,R,t,c⟩ := h
  refine ⟨_,_,k.largest t,?_⟩
  rw [e.image_eq_preimage_symm]
  rcases c with rfl|⟨z,m,rfl⟩
  · left
    ext w
    obtain ⟨y,rfl⟩ := e.surjective w
    rw [Set.mem_preimage,e.symm_apply_apply,Set.mem_setOf_eq,Set.mem_setOf_eq,isolated]
  right
  refine ⟨_,k.marker m,?_⟩
  ext w
  obtain ⟨y,rfl⟩ := e.surjective w
  rw [Set.mem_preimage,e.symm_apply_apply,Set.mem_setOf_eq,Set.mem_setOf_eq,k.zero,shifted]

theorem reflects (k : Preserves e D E) (t : Entails E (e x) (e y)) : Entails D x y := by
  intro L h l
  obtain ⟨p,b,n⟩ := t _ (k.cone h) ⟨_,l,rfl⟩
  exact e.injective n ▸ b

theorem natural (k : Preserves e D E) (x y : X) :
    Entails E (e x) (e y) ↔ Entails D x y := by
  refine ⟨k.reflects,fun h => k.symm.reflects ?_⟩
  rwa [e.symm_apply_apply,e.symm_apply_apply]

end Preserves

#print axioms shift
#print axioms shifted
#print axioms isolated
#print axioms Preserves.symm
#print axioms Preserves.below
#print axioms Preserves.largest
#print axioms Preserves.marker
#print axioms Preserves.cone
#print axioms Preserves.natural

end Answers

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
