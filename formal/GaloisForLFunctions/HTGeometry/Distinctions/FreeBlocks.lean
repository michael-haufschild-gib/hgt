import GaloisForLFunctions.HTGeometry.Distinctions.BlockFamilies

/-!
# Free records among arbitrary partitions

If two partitions separate exactly one common pair, either side
of one partition is a singleton and no other classes are possible.
This pinpoints the free records even when multivalued observations
are allowed.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

namespace Blocks

variable {X E : Type*} {s t : Setoid X} {x y : X} {D : Set (Setoid X)}

def Only (s t : Setoid X) (x y : X) :=
  ∀ a b, ¬s a b → ¬t a b → a = x ∧ b = y ∨ a = y ∧ b = x

namespace Only
variable (h : Only s t x y)
include h

theorem rev : Only s t y x := fun a b i j => (h a b i j).symm

theorem other {z : X} (n : ¬s x y) (u : s x z) (i : z ≠ x) : t y z := by
  have l : ¬s y z := fun m => n (s.trans u (s.symm m))
  have k : y ≠ x := fun e => n (by rw [e])
  exact by_contra fun j => i ((h y z l j).resolve_left (fun p => k p.1)).2

theorem side (_n : ¬s x y) (m : ¬t x y) (z : X) : s x z ∨ s y z := by
  by_cases u : s x z
  · exact .inl u
  by_cases v : s y z
  · exact .inr v
  have i : z ≠ x := fun e => u (by rw [e])
  have j : z ≠ y := fun e => v (by rw [e])
  have k {w : X} (a : ¬s w z) : t w z :=
    by_contra fun b => (h w z a b).elim (fun p => j p.2) (fun p => i p.2)
  exact (m (t.trans (k u) (t.symm (k v)))).elim

theorem single (n : ¬s x y) (m : ¬t x y) :
    (∀ z, s x z → z = x) ∨ ∀ z, s y z → z = y := by
  by_contra p
  have a : ¬∀ z, s x z → z = x := fun k => p (.inl k)
  have b : ¬∀ z, s y z → z = y := fun k => p (.inr k)
  simp only [not_forall] at a b
  obtain ⟨z,u,i⟩ := a
  obtain ⟨w,v,j⟩ := b
  have l : ¬s z w := fun k => n (s.trans (s.trans u k) (s.symm v))
  have g : ¬t z w := fun k => m (t.trans (h.rev.other (fun f => n (s.symm f)) v j)
    (t.symm (t.trans (h.other n u i) k)))
  have f := ((h z w l g).resolve_left fun e => i e.1).1
  exact n (f ▸ u)

theorem star_of (n : ¬s x y) (m : ¬t x y) (l : ∀ z, s x z → z = x) :
    s = questionOf {x} := by
  apply cell_of_others (y := y)
  ext z
  refine ⟨fun k f => n (s.symm ((show z = x from f) ▸ (show s y z from k))),fun i => ?_⟩
  exact (h.side n m z).resolve_left (fun j => i (l _ j))

theorem star (n : ¬s x y) (m : ¬t x y) :
    s = questionOf {x} ∨ s = questionOf {y} := by
  rcases h.single n m with k|k
  · exact .inl (h.star_of n m k)
  exact .inr (h.rev.star_of (fun f => n (s.symm f)) (fun f => m (t.symm f)) k)

end Only

variable (e : E ≃ Slot X)

theorem free_at {a : Set E} (h : Free (rows e D) a) : ∃ p, node e p = a := by
  obtain ⟨s,_,rfl⟩ := h.1
  obtain ⟨d,u⟩ := h.2.1
  obtain ⟨b,⟨t,_,rfl⟩,k⟩ := isolate h u
  obtain ⟨x,y,n,f⟩ := Set.ncard_eq_two.mp (e d).property
  have p : link e n = d := e.symm_apply_eq.mpr (Subtype.ext f.symm)
  have i : ¬s x y := (apart_at e n _).mp (p.symm ▸ u)
  have j : ¬t x y := (apart_at e n _).mp (p.symm ▸ (k _ u).mpr rfl)
  have r : Only s t x y := by
    intro a b l m
    have v : a ≠ b := fun g => l (by rw [g])
    exact (link_eq e v n).mp (((k _ ((apart_at e v _).mpr l)).mp
      ((apart_at e v _).mpr m)).trans p.symm)
  rcases r.star i j with g|g
  · rw [g,apart_question,front_singleton]; exact ⟨_,rfl⟩
  rw [g,apart_question,front_singleton]; exact ⟨_,rfl⟩

theorem Full.chart [Nontrivial X] (h : Full D) : Chart e (rows e D) := by
  intro a
  refine ⟨free_at e,?_⟩
  rintro ⟨x,rfl⟩
  exact ⟨⟨_,h.star x,by rw [apart_question,front_singleton]⟩,node_nonempty e _,free_on e h x⟩

#print axioms Only.side
#print axioms Only.single
#print axioms Only.star
#print axioms free_at
#print axioms Full.chart

end Blocks

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
