import GaloisForLFunctions.HTGeometry.Distinctions.CutPlaces

/-!
# A converse to the capacity theorem

Suppose every two-element subset of an auxiliary set labels a slot,
and the rows of all slots meeting each element are exactly the free rows.
The entire input is then rigid at the level of incidences. This need not
yet determine the other records.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Records

variable {E X : Type*} {C : Set (Set E)}

theorem Robust.third (h : Robust C) : Third (Place C) := by
  intro p q
  by_cases k : p = q
  · subst q
    obtain ⟨x,_⟩ := p.property.2.1
    obtain ⟨a,_,b,_,n⟩ := h.detects x
    by_cases i : p = a
    · exact ⟨b,i.symm ▸ n.symm,i.symm ▸ n.symm⟩
    exact ⟨a,Ne.symm i,Ne.symm i⟩
  by_contra m
  apply k
  apply Subtype.ext
  ext x
  obtain ⟨a,u,b,v,n⟩ := h.detects x
  have f (t : Place C) : t = p ∨ t = q := or_iff_not_imp_left.mpr fun i =>
    by_contra fun j => m ⟨t,i,j⟩
  change p ∈ incident C x ↔ q ∈ incident C x
  rcases f a with rfl|rfl <;> rcases f b with j|j <;> subst_vars <;> tauto

theorem robust_of_two [Finite E] (f : Function.Injective (incident C))
    (g : ∀ x, (incident C x).ncard = 2) : Robust C := by
  have vis (D : Set (Place C)) (l : D.Subsingleton) (x : E) :
      observed D (some x) ≠ (observed D (none : Option E)) := by
    intro k
    have i (p : Place C) (u : p ∈ incident C x) : p ∈ D := by
      by_contra m
      have s : p ∈ observed D (some x) := ⟨u,m⟩
      rw [k] at s
      exact s.elim
    obtain ⟨a,u,b,v,n⟩ := Set.one_lt_ncard_iff_nontrivial.mp
      (show 1 < (incident C x).ncard by rw [g]; decide)
    exact n (l (i _ u) (i _ v))
  intro D l a b k
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => exact (vis D l y k.symm).elim
  | some x =>
    cases b with
    | none => exact (vis D l x k).elim
    | some y =>
      apply congrArg some
      apply f
      refine Set.eq_of_subset_of_ncard_le ?_ (by rw [g,g])
      intro p i
      by_contra j
      have w : p ∈ D := by
        by_contra m
        have t : p ∈ observed D (some x) := ⟨i,m⟩
        rw [k] at t
        exact j t.1
      have m : incident C y ⊆ incident C x := by
        intro q v
        have o : q ∉ D := fun t => j ((l t w) ▸ v)
        have t : q ∈ observed D (some y) := ⟨v,o⟩
        rw [← k] at t
        exact t.1
      exact j ((Set.eq_of_subset_of_ncard_le m (by rw [g,g])).symm ▸ i)

variable (e : E ≃ Slot X)

def spokes (p : X) : Except p ≃ node e p :=
  Equiv.ofBijective (fun t => ⟨link e t.property.symm,(link_node e _ _).mpr (.inl rfl)⟩) (by
    constructor
    · intro a b k
      have l := (link_eq e a.property.symm b.property.symm).mp (congrArg Subtype.val k)
      exact Subtype.ext (l.elim (fun v => v.2) (fun v => (a.property v.2).elim))
    intro x
    obtain ⟨q,n,j⟩ := link_from e x.property
    exact ⟨⟨q,n.symm⟩,Subtype.ext j⟩)

theorem node_size [Finite X] (p : X) : Nat.card (node e p) = Nat.card X - 1 :=
  (Nat.card_congr (spokes e p)).symm.trans (except_card p)

def Chart (C : Set (Set E)) : Prop := ∀ a, Free C a ↔ ∃ p, node e p = a

namespace Chart
variable {e} (c : Chart e C) (m : Third X)

def identify (c : Chart e C) (m : Third X) : X ≃ Place C :=
  Equiv.ofBijective (fun p => ⟨node e p,(c _).mpr ⟨p,rfl⟩⟩)
    ⟨fun _ _ t => node_injective e m (congrArg Subtype.val t),by
      intro a
      obtain ⟨p,k⟩ := (c _).mp a.property
      exact ⟨p,Subtype.ext k⟩⟩

theorem val (p : X) : (c.identify m p).val = node e p := rfl

theorem at_link {p q : X} (n : p ≠ q) :
    incident C (link e n) = {c.identify m p,c.identify m q} := by
  ext a
  obtain ⟨r,rfl⟩ := (c.identify m).surjective a
  change link e n ∈ node e r ↔ _
  rw [link_node,Set.mem_insert_iff,Set.mem_singleton_iff,
    (c.identify m).injective.eq_iff,(c.identify m).injective.eq_iff]

include c m in
theorem injective : Function.Injective (incident C) := by
  intro x y t
  apply e.injective
  apply Subtype.ext
  ext p
  exact Set.ext_iff.mp t (c.identify m p)

include c m in
theorem two (x : E) : (incident C x).ncard = 2 := by
  apply every_link e _ x
  intro p q n
  rw [c.at_link m n,Set.ncard_pair ((c.identify m).injective.ne n)]

include c m in
theorem count_eq : count C = Nat.card X := (Nat.card_congr (c.identify m)).symm

include c m in
theorem saturated [Finite E] [Finite X] (b : Nat.card C ≤ 2 ^ (Nat.card X - 1)) :
    Saturated C := by
  have r := robust_of_two (c.injective m) (c.two m)
  have k : Budget C := by rw [Budget,c.count_eq m]; exact b
  refine ⟨r,k,((lower r).2.mpr ?_).trans ((upper k).2.mpr ?_)⟩
  · intro x
    rw [Nat.card_coe_set_eq,c.two m]
  intro p
  obtain ⟨t,rfl⟩ := (c.identify m).surjective p
  rw [val,node_size,c.count_eq m]

end Chart

theorem cut_chart [Nontrivial X] : Chart e (cuts e) := fun _ => free_iff e

theorem cuts_count [Finite E] [Finite X] [Nonempty X] :
    Nat.card (cuts e) = 2 ^ (Nat.card X - 1) := by
  obtain ⟨p⟩ := ‹Nonempty X›
  rw [Nat.card_eq_of_bijective _ (show Function.Bijective (trace (C := cuts e) (node e p))
    from ⟨unique e p,prescribe e p⟩),subsets,node_size]

theorem cuts_saturated [Finite E] [Finite X] [Nontrivial X] (m : Third X) :
    Saturated (cuts e) := (cut_chart e).saturated m (cuts_count e).le

#print axioms Robust.third
#print axioms robust_of_two
#print axioms node_size
#print axioms Chart.identify
#print axioms Chart.at_link
#print axioms Chart.two
#print axioms Chart.saturated
#print axioms cuts_count
#print axioms cuts_saturated

end Records

end GaloisForLFunctions.HTGeometry.Distinctions
