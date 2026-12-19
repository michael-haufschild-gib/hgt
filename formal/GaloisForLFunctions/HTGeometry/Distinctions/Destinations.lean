import GaloisForLFunctions.HTGeometry.Distinctions.GlobalBalance

/-!
# Where an excess of one answer can go

When an answer class dominates a changed region, the other infinite
classes, taken together, must be as large as its entire changed
part. The proof tracks the destinations in the finite classes too.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

open Cardinal

variable {X Y : Type*} {f g : X → Y} {s : Set X} {c : Y}

/-- Cancel all unchanged positions in the finite classes simultaneously. -/
theorem EqualMass.destinations (u : EqualMass g f) :
    ∃ e : changed f g ↪ X, ∀ x, f (e x) = g x.val ∧
      (Finite (Fibre f (g x.val)) → e x ∈ changed f g) := by
  let d := changed f g
  have pick (y : Y) : ∃ e : Portion g d y ↪ X, ∀ x, f (e x) = y ∧
      (Finite (Fibre f y) → e x ∈ d) := by
    by_cases t : Finite (Fibre f y)
    · obtain ⟨p⟩ := u.cancel (s := d) (fun _ h => not_not.mp h) y t
      exact ⟨⟨fun x => (p x).val.val,fun _ _ eq => p.injective (Subtype.ext (Subtype.ext eq))⟩,
        fun x => ⟨(p x).property,fun _ => (p x).val.property⟩⟩
    obtain ⟨p⟩ := u y
    let i : Portion g d y → Fibre g y := fun x => ⟨x.val.val,x.property⟩
    have hi : Function.Injective i := fun _ _ e =>
      Subtype.ext (Subtype.ext (congrArg (fun z : Fibre g y => z.val) e))
    exact ⟨⟨fun x => (p (i x)).val,fun _ _ eq => hi (p.injective (Subtype.ext eq))⟩,
      fun x => ⟨(p (i x)).property,fun l => (t l).elim⟩⟩
  choose a r using pick
  let b (x : d) := a (g x.val) ⟨x,rfl⟩
  have val (x : d) : f (b x) = g x.val := (r _ ⟨x,rfl⟩).1
  have inj : Function.Injective b := by
    intro x y e
    have t := (val x).symm.trans ((congrArg f e).trans (val y))
    have k {z} (p : g y.val = z) : a z ⟨y,p⟩ = b y := by subst z; rfl
    exact congrArg (fun z : Portion g d (g x.val) => z.val)
      ((a (g x.val)).injective (a₁ := ⟨x,rfl⟩) (a₂ := ⟨y,t.symm⟩) (e.trans (k t.symm).symm))
  exact ⟨⟨b,inj⟩,fun x => r _ ⟨x,rfl⟩⟩

theorem Global.destination_bound (h : Global f s) (c : Y) :
    #(Portion f s c) ≤ #(Receivers f c) + #(Rest f s c) := by
  obtain ⟨g,u,rfl⟩ := h
  obtain ⟨e,t⟩ := u.destinations
  let d := changed f g
  have n (x : Portion f d c) : f (e x.val) ≠ c :=
    fun k => x.val.property ((t _).1.symm.trans (k.trans x.property.symm))
  let k (x : Portion f d c) : Receivers f c ⊕ Rest f d c :=
    if p : Finite (Fibre f (g x.val.val)) then Sum.inr ⟨⟨e x.val,(t _).2 p⟩,n x⟩
    else Sum.inl ⟨e x.val,n x,by rw [(t x.val).1]; exact not_finite_iff_infinite.mp p⟩
  let back : Receivers f c ⊕ Rest f d c → X :=
    Sum.elim (fun z => z.val) (fun z => z.val.val)
  have b (x) : back (k x) = e x.val := by unfold k; split <;> rfl
  have inj : Function.Injective k := fun x y v =>
    Subtype.ext (e.injective ((b x).symm.trans ((congrArg back v).trans (b y))))
  have l := Cardinal.mk_le_of_injective inj
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id] at l
  exact l

theorem receivers_infinite (p : Nonempty (Receivers f c)) : Infinite (Receivers f c) := by
  obtain ⟨⟨x,n,i⟩⟩ := p
  let k : Fibre f (f x) → Receivers f c := fun a =>
    ⟨a.val,fun e => n (a.property.symm.trans e),by rw [a.property]; exact i⟩
  exact Infinite.of_injective k
    (fun _ _ e => Subtype.ext (congrArg (fun w : Receivers f c => w.val) e))

theorem Global.absorbs (h : Global f s) (d : Dominates f s c) : Absorbs f s c := by
  obtain ⟨i,w⟩ := h.full_exterior d
  have r := h.destination_bound c
  have v : #(Receivers f c) ≠ 0 := by
    intro p
    rw [p,zero_add] at r
    exact d.not_ge r
  have z := Cardinal.infinite_iff.mp (receivers_infinite (Cardinal.mk_ne_zero_iff.mp v))
  refine ⟨i,w,le_of_not_gt fun k => ?_⟩
  exact (Cardinal.add_lt_of_lt (z.trans k.le) k d).not_ge r

#print axioms EqualMass.destinations
#print axioms Global.destination_bound
#print axioms Global.absorbs

end GaloisForLFunctions.HTGeometry.Distinctions
