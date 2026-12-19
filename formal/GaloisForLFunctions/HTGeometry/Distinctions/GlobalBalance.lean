import GaloisForLFunctions.HTGeometry.Distinctions.InfiniteMotion

/-!
# The cardinal obstruction to changing a region

With the exterior fixed pointwise, no answer may occupy more
places inside than all the others together. If only the answers
outside are fixed, an imbalance is possible. It has to be absorbed
by an infinite class with a full exterior and enough other infinite
classes to receive the excess.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

open Cardinal
variable {X Y : Type*} {f g : X → Y} {s : Set X} {c : Y}

def Global (f : X → Y) (s : Set X) : Prop :=
  ∃ g, EqualMass g f ∧ changed f g = s

theorem Possible.global (h : Possible f s) : Global f s := by
  obtain ⟨e,r⟩ := h
  exact ⟨f ∘ e,equalMass_iff.mpr ⟨e,rfl⟩,Set.ext fun x => (r.support x).symm⟩

abbrev Portion (f : X → Y) (s : Set X) (c : Y) := Fibre (onSet f s) c
abbrev Rest (f : X → Y) (s : Set X) (c : Y) := Other (onSet f s) c
abbrev Exterior (f : X → Y) (s : Set X) (c : Y) := {x : Fibre f c // x.val ∉ s}
abbrev Receivers (f : X → Y) (c : Y) :=
  {x // f x ≠ c ∧ Infinite (Fibre f (f x))}

def Dominates (f : X → Y) (s : Set X) (c : Y) : Prop :=
  #(Rest f s c) < #(Portion f s c)

def Absorbs (f : X → Y) (s : Set X) (c : Y) : Prop :=
  Infinite (Fibre f c) ∧ #(Fibre f c) ≤ #(Exterior f s c) ∧
    #(Portion f s c) ≤ #(Receivers f c)

theorem local_balance :
    Possible f s ↔ ∀ c, #(Portion f s c) ≤ #(Rest f s c) := by
  rw [possible_iff_room]
  change Room (onSet f s) ↔ _
  constructor
  · rintro ⟨k,d,i⟩ c
    let b : Portion f s c → Rest f s c :=
      fun x => ⟨k x.val,fun u => d x.val (u.trans x.property.symm)⟩
    exact Cardinal.mk_le_of_injective (f := b) fun x y p =>
      Subtype.ext (i _ _ (x.property.trans y.property.symm) (congrArg (fun v : Rest f s c =>
        v.val) p))
  intro h
  let k (c : Y) := ((Cardinal.le_def _ _).mp (h c)).some
  let b (x : s) := k (onSet f s x) ⟨x,rfl⟩
  refine ⟨fun x => (b x).val,fun x => (b x).property,fun x y t p => ?_⟩
  have e {c : Y} (v : onSet f s y = c) : (k c ⟨y,v⟩).val = (b y).val := by
    subst c
    rfl
  exact congrArg (fun z : Portion f s (onSet f s x) => z.val)
    ((k (onSet f s x)).injective (a₁ := ⟨x,rfl⟩) (a₂ := ⟨y,t.symm⟩)
      (Subtype.ext (p.trans (e t.symm).symm)))

theorem inside_bound : #(Portion f s c) ≤ #(Fibre f c) :=
  Cardinal.mk_le_of_injective (f := fun x : Portion f s c =>
    (⟨x.val.val,x.property⟩ : Fibre f c)) fun _ _ e =>
      Subtype.ext (Subtype.ext (congrArg (fun z : Fibre f c => z.val) e))

theorem Global.finite_bound (h : Global f s) (r : Finite (Fibre f c)) :
    #(Portion f s c) ≤ #(Rest f s c) := by
  obtain ⟨g,u,rfl⟩ := h
  obtain ⟨e⟩ := u.cancel (s := changed f g) (fun _ p => not_not.mp p) c r
  let k : Portion g (changed f g) c → Rest f (changed f g) c := fun x =>
    ⟨x.val,fun z => x.val.property (x.property.trans z.symm)⟩
  rw [← Cardinal.mk_congr e]
  exact Cardinal.mk_le_of_injective (f := k) fun _ _ p =>
    Subtype.ext (congrArg (fun z : Rest f (changed f g) c => z.val) p)

/-- Each occurrence of c after the change is either exterior, or
on a changed point whose original answer was different. -/
theorem Global.outside_bound (h : Global f s) (c : Y) :
    #(Fibre f c) ≤ #(Exterior f s c) + #(Rest f s c) := by
  obtain ⟨g,u,rfl⟩ := h
  let s := changed f g
  let k (x : Fibre g c) : Exterior f s c ⊕ Rest f s c :=
    if p : x.val ∈ s then Sum.inr ⟨⟨x.val,p⟩,fun e => p (x.property.trans e.symm)⟩
    else Sum.inl ⟨⟨x.val,(not_not.mp p : g x.val = f x.val).symm.trans x.property⟩,p⟩
  let back : Exterior f s c ⊕ Rest f s c → X :=
    Sum.elim (fun z => z.val.val) (fun z => z.val.val)
  have b (x) : back (k x) = x.val := by unfold k; split <;> rfl
  have inj : Function.Injective k := fun x y e =>
    Subtype.ext ((b x).symm.trans ((congrArg back e).trans (b y)))
  have l := Cardinal.mk_le_of_injective inj
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_congr (u c).some] at l
  exact l

theorem Global.full_exterior (h : Global f s) (d : Dominates f s c) :
    Infinite (Fibre f c) ∧ #(Fibre f c) ≤ #(Exterior f s c) := by
  have inf : Infinite (Fibre f c) :=
    not_finite_iff_infinite.mp fun z => d.not_ge (h.finite_bound z)
  refine ⟨inf,le_of_not_gt fun k => ?_⟩
  exact (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk _) k
    (lt_of_lt_of_le d inside_bound)).not_ge (h.outside_bound c)

#print axioms Possible.global
#print axioms local_balance
#print axioms Global.finite_bound
#print axioms Global.outside_bound
#print axioms Global.full_exterior

end GaloisForLFunctions.HTGeometry.Distinctions
