import GaloisForLFunctions.HTGeometry.Distinctions.Atoms

/-!
# The full fibre of one visible change

At a first distinction a support determines the new answers.
It need not determine the permutation. The set of all internal
realizations is canonically a square once either side is named.
Inversion interchanges the two entries and fixes the diagonal.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

variable {X Y : Type*} {f : X → Y} {s : Set X} {o : X}

abbrev Left (f : X → Y) (s : Set X) (o : X) := {x // x ∈ s ∧ f x = f o}
abbrev Right (f : X → Y) (s : Set X) (o : X) := {x // x ∈ s ∧ f x ≠ f o}
abbrev Pairing (f : X → Y) (s : Set X) (o : X) := Left f s o ≃ Right f s o
abbrev Actual (f : X → Y) (s : Set X) := {e : Equiv.Perm X // Realizes f s e}

def Actual.back (a : Actual f s) : Actual f s := ⟨a.val.symm,a.property.back⟩

theorem Actual.back_back (a : Actual f s) : a.back.back = a := rfl

theorem First.opposite (h : First f) {x y z : X}
    (p : f x ≠ f z) (q : f y ≠ f z) : f x = f y :=
  (h.covers p y).resolve_right q |>.symm

theorem First.record (h : First f) (a b : Actual f s) : f ∘ a.val = f ∘ b.val := by
  funext x
  by_cases p : x ∈ s
  · exact h.opposite (a.property.1 _ p) (b.property.1 _ p)
  simp only [Function.comp_apply,a.property.2 _ p,b.property.2 _ p]

theorem First.visible_iff (h : First f) {t : Set X} (a : Actual f s) (b : Actual f t) :
    f ∘ a.val = f ∘ b.val ↔ s = t := by
  constructor
  · intro e
    ext x
    rw [a.property.support,b.property.support,show f (a.val x) = f (b.val x) from congrFun e x]
  rintro rfl
  exact h.record a b

variable (h : First f)

def First.direction (h : First f) (o : X) (a : Actual f s) : Pairing f s o where
  toFun x := ⟨a.val x.val,a.property.stays x.property.1,
    fun e => a.property.1 _ x.property.1 (e.trans x.property.2.symm)⟩
  invFun y := ⟨a.val.symm y.val,a.property.back.stays y.property.1,
    h.opposite (a.property.back.1 _ y.property.1) y.property.2.symm⟩
  left_inv _ := Subtype.ext (a.val.symm_apply_apply _)
  right_inv _ := Subtype.ext (a.val.apply_symm_apply _)

namespace Pairing

variable (u v : Pairing f s o)

def weave (x : X) : X :=
  if p : x ∈ s then
    if q : f x = f o then (u ⟨x,p,q⟩).val else (v.symm ⟨x,p,q⟩).val
  else x

theorem left (x : Left f s o) : weave u v x.val = (u x).val := by
  rw [weave,dif_pos x.property.1,dif_pos x.property.2]

theorem right (y : Right f s o) : weave u v y.val = (v.symm y).val := by
  rw [weave,dif_pos y.property.1,dif_neg y.property.2]

theorem outside (x : X) (p : x ∉ s) : weave u v x = x := by
  rw [weave,dif_neg p]

theorem inverse (x : X) : weave v u (weave u v x) = x := by
  by_cases p : x ∈ s
  · by_cases q : f x = f o
    · rw [left u v ⟨x,p,q⟩,right,u.symm_apply_apply]
    rw [right u v ⟨x,p,q⟩,left,v.apply_symm_apply]
  rw [outside u v x p,outside v u x p]

def assemble : Actual f s := by
  refine ⟨⟨weave u v,weave v u,inverse u v,inverse v u⟩,?_,outside u v⟩
  intro x p
  change f (weave u v x) ≠ f x
  by_cases q : f x = f o
  · rw [left u v ⟨x,p,q⟩]
    exact fun e => (u ⟨x,p,q⟩).property.2 (e.trans q)
  rw [right u v ⟨x,p,q⟩]
  exact fun e => q (e.symm.trans (v.symm ⟨x,p,q⟩).property.2)

theorem reverse : (assemble u v).back = assemble v u := rfl

theorem direction_assemble : h.direction o (assemble u v) = u :=
  Equiv.ext fun x => Subtype.ext (left u v x)

theorem assemble_direction (a : Actual f s) :
    assemble (h.direction o a) (h.direction o a.back) = a := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change weave (h.direction o a) (h.direction o a.back) x = a.val x
  by_cases p : x ∈ s
  · by_cases q : f x = f o
    · exact left _ _ ⟨x,p,q⟩
    exact right _ _ ⟨x,p,q⟩
  exact (outside _ _ x p).trans (a.property.2 _ p).symm

end Pairing

def First.realizations (h : First f) (s : Set X) (o : X) :
    Actual f s ≃ Pairing f s o × Pairing f s o where
  toFun a := (h.direction o a,h.direction o a.back)
  invFun u := Pairing.assemble u.1 u.2
  left_inv := Pairing.assemble_direction h
  right_inv u := Prod.ext (Pairing.direction_assemble h _ _) (Pairing.direction_assemble h u.2 u.1)

theorem First.inverse_coordinates (a : Actual f s) (o : X) :
    h.realizations s o a.back = (h.realizations s o a).swap := rfl

theorem Actual.diagonal (a : Actual f s) (o : X) :
    Function.Involutive a.val ↔ h.direction o a = h.direction o a.back := by
  constructor
  · intro i
    have t : a = a.back := by
      apply Subtype.ext
      apply Equiv.ext
      intro x
      exact a.val.injective ((i x).trans (a.val.apply_symm_apply x).symm)
    exact congrArg (h.direction o) t
  intro e
  have t : a = a.back := (h.realizations s o).injective (Prod.ext e e.symm)
  intro x
  exact (congrArg (fun b : Actual f s => b.val (a.val x)) t).trans (a.val.symm_apply_apply x)

abbrev Reversals (f : X → Y) (s : Set X) := {a : Actual f s // Function.Involutive a.val}

def First.reversals (h : First f) (s : Set X) (o : X) : Reversals f s ≃ Pairing f s o where
  toFun a := h.direction o a.val
  invFun u := ⟨Pairing.assemble u u,fun x => Pairing.inverse u u x⟩
  left_inv a := Subtype.ext (by
    change Pairing.assemble (h.direction o a.val) (h.direction o a.val) = a.val
    have p := Pairing.assemble_direction (o := o) h a.val
    rwa [← (Actual.diagonal h a.val o).mp a.property] at p)
  right_inv u := Pairing.direction_assemble h u u

include h in
theorem First.possible (o : X) :
    Possible f s ↔ Nonempty (Pairing f s o) :=
  ⟨fun ⟨e,r⟩ => ⟨h.direction o ⟨e,r⟩⟩,fun ⟨u⟩ =>
    ⟨(Pairing.assemble u u).val,(Pairing.assemble u u).property⟩⟩

#print axioms First.visible_iff
#print axioms Pairing.inverse
#print axioms Pairing.assemble_direction
#print axioms First.inverse_coordinates
#print axioms Actual.diagonal
#print axioms First.reversals
#print axioms First.possible

end GaloisForLFunctions.HTGeometry.Distinctions
