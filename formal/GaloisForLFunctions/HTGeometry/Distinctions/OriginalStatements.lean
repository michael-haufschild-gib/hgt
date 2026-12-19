import GaloisForLFunctions.HTGeometry.Distinctions.RepresentableSupports

/-!
# Exact descent to the original statements

Marking losses with a least statement of uncertainty is
necessary and sufficient for descent. Marking the indivisible
losses also suffices. Only losses with partners need a mark.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Profiles

namespace Cuts

open DedekindCut

variable {P Q R : DedekindCut B}

variable {S T : Set (Loss B)} {p q : Core (DedekindCut B)}

variable {f : Loss B ≃ Loss C}

variable {i : DedekindCut B ≃o DedekindCut C}

def Restriction (i : DedekindCut B ≃o DedekindCut C) (e : B ≃o C) :=
  ∀ x, i (principal x) = principal (e x)

theorem Restriction.descends {e : B ≃o C} (k : Restriction i e) : Descends i := by
  intro P
  constructor
  · rintro ⟨y,t⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,i.injective (t.trans (k x).symm)⟩
  rintro ⟨x,rfl⟩
  exact ⟨_,k x⟩

namespace Descends

theorem symm (h : Descends i) : Descends i.symm := by
  intro Q
  rw [← h (i.symm Q),i.apply_symm_apply]

def value (h : Descends i) (x : B) : C := ((h _).mpr ⟨x,rfl⟩).choose

theorem represents (h : Descends i) (x : B) : i (principal x) = principal (h.value x) :=
  ((h _).mpr ⟨x,rfl⟩).choose_spec

theorem back (h : Descends i) (x : B) : h.symm.value (h.value x) = x := by
  rw [← principal_inj,← h.symm.represents,← h.represents,i.symm_apply_apply]

def original (h : Descends i) : B ≃o C where
  toFun := h.value
  invFun := h.symm.value
  left_inv := h.back
  right_inv := h.symm.back
  map_rel_iff' := by
    intro x y
    change h.value x ≤ h.value y ↔ x ≤ y
    rw [← principal_le_principal,← h.represents,← h.represents,i.le_iff_le,
      principal_le_principal]

theorem unique (h : Descends i) : ∃! e : B ≃o C, Restriction i e := by
  refine ⟨_,(show Restriction i h.original from h.represents),fun e k => ?_⟩
  exact OrderIso.ext (funext fun x => principal_inj.mp ((k x).symm.trans (h.represents x)))

end Descends

theorem lift_iff (h : Symmetry f) (k : Acts f i) :
    (∃! e : B ≃o C, Restriction i e) ↔ ∀ u, Exposed u → (Located (f u) ↔ Located u) := by
  rw [← descent h k]
  exact ⟨fun ⟨_,t,_⟩ => t.descends,Descends.unique⟩

theorem indivisible_value (h : Indivisible u) : Realized (extent u) := by
  obtain ⟨x,w,rfl⟩ := indivisible_iff.mp h
  exact ⟨_,extent_forget w⟩

theorem Acts.marked (k : Acts f i)
    (m : ∀ u, Exposed u → Indivisible u → Indivisible (f u)) (t : Realized P) :
    Realized (i P) := by
  by_cases b : TwoSided P
  · obtain ⟨x,rfl⟩ := t
    have w := principal_wide.mp b.1
    have a := extent_forget w
    have l : Exposed (forget x) := exposed.mpr (a.symm ▸ b)
    rw [← a,k _ l]
    exact indivisible_value (m _ l (region_indivisible w))
  exact one_sided (mt (map_two _).mp b)

theorem marked_lift (h : Symmetry f) (k : Acts f i)
    (m : ∀ u, Exposed u → (Indivisible (f u) ↔ Indivisible u)) :
    ∃! e : B ≃o C, Restriction i e := by
  apply Descends.unique
  intro P
  refine ⟨fun t => ?_,k.marked (fun u a => (m u a).mpr)⟩
  have j (v : Loss C) (a : Exposed v) (b : Indivisible v) : Indivisible (f.symm v) :=
    (m _ ((h.symm.visible _).mpr a)).mp (by rw [f.apply_symm_apply]; exact b)
  have z := (k.symm h).marked j t
  rwa [i.symm_apply_apply] at z

#print axioms Restriction.descends
#print axioms Descends.original
#print axioms Descends.unique
#print axioms lift_iff
#print axioms indivisible_value
#print axioms Acts.marked
#print axioms marked_lift

end Cuts

end Profiles

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
