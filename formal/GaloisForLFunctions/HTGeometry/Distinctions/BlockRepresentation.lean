import GaloisForLFunctions.HTGeometry.Distinctions.FreeBlocks

/-!
# Representation by complete families of blocks

A table satisfies the positive witness test exactly when it records
some family of observations in which every nonempty set occurs as a
block. A free row determines all readings precisely when each block
through that place occurs only once.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

namespace Blocks

universe u
variable {X : Type*} {E : Type u} {C : Set (Set E)} {D : Set (Setoid X)}

def Determined (C : Set (Set E)) : Prop :=
  ∀ p : Place C, Function.Injective (trace (C := C) p.val)

theorem recover_rows (h : Positive C) : rows h.slots (experiments h.slots C) = C := by
  ext a
  exact ⟨by rintro ⟨r,k,rfl⟩; exact k,fun i =>
    ⟨h.read i,(show apart h.slots (h.read i) ∈ C by rw [h.pattern]; exact i),h.pattern i⟩⟩

theorem full (h : Positive C) : Full (experiments h.slots C) := by
  rintro S ⟨p,i⟩
  let g := front h.slots S
  obtain ⟨a,k⟩ := p.property.2.2 {x | x.val ∈ g}
  have b : cell (h.read a.property) p = cell (questionOf S) p := by
    apply (same_trace h.slots p _ _).mp
    intro d l
    rw [h.pattern,apart_question]
    exact Set.ext_iff.mp k ⟨d,l⟩
  exact ⟨_,(show apart h.slots (h.read a.property) ∈ C by rw [h.pattern]; exact a.property),
    p,b.trans (test_yes i)⟩

variable (e : E ≃ Slot X)

theorem intersection {a b : X} (n : a ≠ b) {y : E} (i : y ∈ node e a) (j : y ∈ node e b) :
    y = link e n := by
  obtain ⟨z,k,rfl⟩ := link_from e i
  have w := ((link_node e k _).mp j).resolve_left n.symm
  exact (link_eq e k n).mpr (.inl ⟨rfl,w.symm⟩)

theorem chart_simple (c : Chart e (rows e D)) :
    Determined (rows e D) ↔ Simple D := by
  constructor
  · intro h s i t j x g
    have l := (same_trace e x s t).mpr g
    let p : Place (rows e D) := ⟨node e x,(c _).mpr ⟨x,rfl⟩⟩
    let a : rows e D := ⟨_,s,i,rfl⟩
    let b : rows e D := ⟨_,t,j,rfl⟩
    have v : trace p.val a = trace p.val b := Set.ext fun d => l _ d.property
    exact apart_injective e (congrArg Subtype.val (h p v))
  rintro h p ⟨_,s,i,rfl⟩ ⟨_,t,j,rfl⟩ k
  obtain ⟨x,l⟩ := (c _).mp p.property
  have w : cell s x = cell t x := by
    apply (same_trace e _ _ _).mp
    rw [l]
    exact fun d u => Set.ext_iff.mp k ⟨d,u⟩
  exact Subtype.ext (congrArg (apart e) (h i j _ w))

theorem chart_irredundant (c : Chart e C) (p : Place C) : Irredundant p := by
  intro q r i j k
  obtain ⟨x,u⟩ := (c _).mp p.property
  obtain ⟨y,v⟩ := (c _).mp q.property
  obtain ⟨z,w⟩ := (c _).mp r.property
  have n : x ≠ y := fun d => i (Subtype.ext (by rw [← u,← v,d]))
  have m : z ≠ x := fun d => j (Subtype.ext (by rw [← u,← w,d]))
  rw [← u,← v,← w] at k
  have a := (link_node e n z).mp (k ⟨(link_node e n _).mpr (.inl rfl),
    (link_node e n _).mpr (.inr rfl)⟩)
  exact Subtype.ext (by rw [← v,← w,a.resolve_left m])

theorem chart_explains (t : Third X) (c : Chart e (rows e D)) (p : Place (rows e D)) : Explains p := by
  obtain ⟨x,k⟩ := (c _).mp p.property
  rintro _ ⟨s,_,rfl⟩ d u
  have w {y : X} (j : ¬s x y) (i : d ∈ node e y) :
      ∃ q : Place (rows e D), q ≠ p ∧ d ∈ q.val ∧ p.val ∩ q.val ⊆ apart e s := by
    have n : x ≠ y := fun l => j (by rw [l])
    let q : Place (rows e D) := ⟨node e y,(c _).mpr ⟨y,rfl⟩⟩
    have m : q ≠ p := by
      intro g
      have l := congrArg Subtype.val g
      change node e y = p.val at l
      exact n (node_injective e t (k.trans l.symm))
    refine ⟨q,m,i,fun z f => ?_⟩
    rw [intersection e n (k.symm ▸ f.1) f.2]
    exact (apart_at e n s).mpr j
  obtain ⟨a,b,n,t⟩ := Set.ncard_eq_two.mp (e d).property
  have t' : link e n = d := e.symm_apply_eq.mpr (Subtype.ext t.symm)
  have v := (apart_at e n s).mp (t'.symm ▸ u)
  by_cases j : s x a
  · exact w (y := b) (fun m => v (s.trans (s.symm j) m))
      (by rw [← t',link_node]; exact .inr rfl)
  exact w j (by rw [← t',link_node]; exact .inl rfl)

theorem Full.positive [Nontrivial X] (m : Third X) (h : Full D) : Positive (rows e D) := by
  have c := h.chart e
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  refine ⟨⟨⟨node e p,(c _).mpr ⟨p,rfl⟩⟩⟩,?_,fun q =>
    ⟨chart_irredundant e c q,chart_explains e m c q⟩⟩
  intro d
  obtain ⟨x,y,n,g⟩ := Set.ncard_eq_two.mp (e d).property
  exact ⟨_,((c _).mpr ⟨x,rfl⟩).1,(show x ∈ (e d).val by rw [g]; exact .inl rfl)⟩

theorem positive_iff :
    Positive C ↔ ∃ X : Type u, Nontrivial X ∧ Third X ∧ ∃ (e : E ≃ Slot X)
      (D : Set (Setoid X)), Full D ∧ C = rows e D := by
  refine ⟨fun h => ⟨Place C,h.many,h.third,h.slots,_,full h,(recover_rows h).symm⟩,?_⟩
  rintro ⟨X,n,m,f,D,h,rfl⟩
  exact h.positive f m

theorem determined_iff (h : Positive C) :
    Determined C ↔ Simple (experiments h.slots C) := by
  letI := h.many
  have k := chart_simple h.slots ((full h).chart h.slots)
  rwa [recover_rows h] at k

#print axioms recover_rows
#print axioms full
#print axioms chart_simple
#print axioms Full.positive
#print axioms positive_iff
#print axioms determined_iff

end Blocks

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
