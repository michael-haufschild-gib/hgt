import GaloisForLFunctions.HTGeometry.Distinctions.Destinations

/-!
# Construction with an infinite exterior

First move a monochromatic subset into other infinite answer
classes without changing any outside answer. A disjoint internal
permutation can then be imposed. Together these constructions
realize every cardinally admissible region.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

open Cardinal

variable {X Y : Type*} {f : X → Y} {s t u : Set X} {c : Y}

theorem Global.add_local (v : Global f t) (w : Possible f u) (d : Disjoint t u) :
    Global f (t ∪ u) := by
  obtain ⟨g,m,rfl⟩ := v
  obtain ⟨e,r⟩ := w
  obtain ⟨k,eq⟩ := equalMass_iff.mp m
  refine ⟨g ∘ e,equalMass_iff.mpr ⟨e.trans k,by rw [eq]; rfl⟩,?_⟩
  ext x
  by_cases p : x ∈ u
  · have a := Set.disjoint_left.mp d
    have n : e x ∉ changed f g := fun h => a h (r.stays p)
    have l : g (e x) = f (e x) := not_not.mp n
    exact iff_of_true (fun b => r.1 _ p (l.symm.trans b)) (.inr p)
  change g (e x) ≠ f x ↔ x ∈ changed f g ∪ u
  rw [r.2 x p,Set.mem_union,or_iff_left p]
  rfl

private theorem add_infinite (y : Y) (n : y ≠ c)
    (k : t → Receivers f c) (i : Function.Injective k)
    (p : ∀ x ∈ t, f x = c)
    (g : X → Y) (inside : ∀ a : t, g a.val = f (k a).val)
    (outside : ∀ x ∉ t, g x = f x) :
    #(Fibre g y) = #(Fibre f y) := by
  have old (x) (r : f x = y) : x ∉ t := fun q => n (r.symm.trans (p x q))
  have le : #(Fibre f y) ≤ #(Fibre g y) := Cardinal.mk_subtype_le_of_subset
    fun x r => (outside x (old x r)).trans r
  apply le_antisymm _ le
  by_cases j : Infinite (Fibre f y)
  · let b (x : Fibre g y) : Fibre f y ⊕ Fibre f y :=
      if q : x.val ∈ t then .inl ⟨(k ⟨x.val,q⟩).val,(inside _).symm.trans x.property⟩
      else .inr ⟨x.val,(outside _ q).symm.trans x.property⟩
    have inj : Function.Injective b := by
      intro x z e
      by_cases a : x.val ∈ t <;> by_cases b' : z.val ∈ t
      · simp only [b,dif_pos a,dif_pos b'] at e
        have w : k ⟨x.val,a⟩ = k ⟨z.val,b'⟩ :=
          Subtype.ext (congrArg (fun v : Fibre f y => v.val) (Sum.inl.inj e))
        exact Subtype.ext (congrArg (fun v : t => v.val) (i w))
      · simp only [b,dif_pos a,dif_neg b'] at e
        cases e
      · simp only [b,dif_neg a,dif_pos b'] at e
        cases e
      simp only [b,dif_neg a,dif_neg b'] at e
      exact Subtype.ext (congrArg (fun v : Fibre f y => v.val) (Sum.inr.inj e))
    have u := Cardinal.mk_le_of_injective inj
    rwa [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.add_eq_left
      (Cardinal.infinite_iff.mp j) le_rfl] at u
  apply Cardinal.mk_subtype_le_of_subset
  intro x e
  have q : x ∉ t := by
    intro a
    have r := (k ⟨x,a⟩).property.2
    rw [← inside,e] at r
    exact j r
  exact (outside _ q).symm.trans e

theorem Absorbs.mono (h : Absorbs f s c) (l : t ⊆ s) : Absorbs f t c := by
  refine ⟨h.1,h.2.1.trans (Cardinal.mk_subtype_le_of_subset
    (fun _ k p => k (l p))),?_⟩
  let e : Portion f t c → Portion f s c := fun a => ⟨⟨a.val.val,l a.val.property⟩,a.property⟩
  exact (Cardinal.mk_le_of_injective (f := e) fun _ _ r =>
    Subtype.ext (Subtype.ext (congrArg (fun a : Portion f s c => a.val.val) r))).trans h.2.2

theorem Absorbs.mono_support (h : Absorbs f s c) (p : ∀ x ∈ s, f x = c) :
    Global f s := by
  obtain ⟨b⟩ := (Cardinal.le_def _ _).mp h.2.2
  let k (x : s) : Receivers f c := b ⟨x,p _ x.property⟩
  have i : Function.Injective k := fun _ _ e =>
    congrArg (fun a : Portion f s c => a.val) (b.injective e)
  let g (x : X) := if q : x ∈ s then f (k ⟨x,q⟩).val else f x
  have ins (x : s) : g x.val = f (k x).val := dif_pos x.property
  have out (x : X) (q : x ∉ s) : g x = f x := dif_neg q
  have lost (x : X) (q : x ∈ s) : g x ≠ c :=
    fun e => (k ⟨x,q⟩).property.1 ((ins ⟨x,q⟩).symm.trans e)
  refine ⟨g,fun y => Cardinal.eq.mp ?_,?_⟩
  · by_cases r : y = c
    · subst y
      have sub : #(Exterior f s c) ≤ #(Fibre g c) := by
        let e : Exterior f s c → Fibre g c :=
          fun a => ⟨a.val.val,(out _ a.property).trans a.val.property⟩
        exact Cardinal.mk_le_of_injective (f := e) fun _ _ w =>
          Subtype.ext (Subtype.ext (congrArg (fun z : Fibre g c => z.val) w))
      refine le_antisymm (Cardinal.mk_subtype_le_of_subset ?_) (h.2.1.trans sub)
      intro x w
      exact (out x (fun q => lost x q w)).symm.trans w
    exact add_infinite y r k i p g ins out
  ext x
  exact ⟨fun w => by by_contra q; exact w (out x q),
    fun q e => lost x q (e.trans (p x q))⟩

/-- A local pairing exhausts the smaller side of a region. -/
theorem partial_cover (d : Dominates f s c) :
    ∃ u ⊆ s, Possible f u ∧ ∀ x ∈ s \ u, f x = c := by
  obtain ⟨b⟩ := (Cardinal.le_def _ _).mp d.le
  let a : Rest f s c → X := fun x => x.val.val
  let z : Rest f s c → X := fun x => (b x).val.val
  have n (x y : Rest f s c) : f (a x) ≠ f (z y) :=
    fun e => x.property (e.trans (b y).property)
  let k : Rest f s c ⊕ Rest f s c → X := Sum.elim a z
  have inj : Function.Injective k := by
    rintro (x|x) (y|y) p
    · exact congrArg Sum.inl (Subtype.ext (Subtype.ext p))
    · exact (n _ _ (congrArg f p)).elim
    · exact (n _ _ (congrArg f p.symm)).elim
    exact congrArg Sum.inr (b.injective (Subtype.ext (Subtype.ext p)))
  let p := Equiv.ofInjective k inj
  let r : Equiv.Perm (Rest f s c ⊕ Rest f s c) := Equiv.sumComm _ _
  refine ⟨Set.range k,?_,⟨r.extendDomain p,?_,?_⟩,?_⟩
  · rintro _ ⟨(x|x),rfl⟩
    · exact x.val.property
    exact (b x).val.property
  · rintro _ ⟨i,rfl⟩
    have eq : r.extendDomain p (k i) = k (r i) :=
      Equiv.Perm.extendDomain_apply_image r p i
    rw [eq]
    rcases i with x|x
    · exact (n x x).symm
    exact n x x
  · exact fun _ q => Equiv.Perm.extendDomain_apply_not_subtype r p q
  intro x e
  by_contra m
  exact e.2 ⟨.inl ⟨⟨x,e.1⟩,m⟩,rfl⟩

theorem global_iff :
    Global f s ↔ ∀ c, Dominates f s c → Absorbs f s c := by
  refine ⟨fun h _ => h.absorbs,fun h => ?_⟩
  by_cases p : Possible f s
  · exact p.global
  obtain ⟨c,t⟩ := not_forall.mp (mt local_balance.mpr p)
  have d : Dominates f s c := lt_of_not_ge t
  obtain ⟨u,l,r,z⟩ := partial_cover d
  have a := ((h _ d).mono (show s \ u ⊆ s from fun _ v => v.1)).mono_support z
  have b := a.add_local r (Set.disjoint_left.mpr fun _ q => q.2)
  have e : (s \ u) ∪ u = s := by
    ext x
    exact ⟨fun w => w.elim (fun t => t.1) (fun t => l t),
      fun w => if g : x ∈ u then .inr g else .inl ⟨w,g⟩⟩
  rwa [e] at b

#print axioms Global.add_local
#print axioms Absorbs.mono
#print axioms Absorbs.mono_support
#print axioms partial_cover
#print axioms global_iff

end GaloisForLFunctions.HTGeometry.Distinctions
