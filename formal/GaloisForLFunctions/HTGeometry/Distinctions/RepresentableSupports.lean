import GaloisForLFunctions.HTGeometry.Distinctions.CompletionFromCompatibility

/-!
# Which completed symmetries preserve the original language?

A support is representable exactly when there is a least
statement containing every uncertainty. This single bit on
exposed losses tests whether a completed symmetry descends.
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

def Realized (P : DedekindCut B) := ∃ x : B, P = principal x

def Located (u : Loss B) := ∃ r : B, ∀ s, u ≤ forget s ↔ r ≤ s

theorem realized : Realized (extent u) ↔ Located u := by
  constructor
  · rintro ⟨x,k⟩
    exact ⟨x,fun s => by rw [← extent_below,k,principal_le_principal]⟩
  rintro ⟨x,k⟩
  refine ⟨x,le_antisymm (extent_below.mpr ((k x).mpr le_rfl)) (from_above.mpr ?_)⟩
  intro y h
  exact principal_le_principal.mpr ((k y).mp (extent_below.mp h))

theorem principal_not (x : B) : principal xᶜ = (principal x)ᶜ :=
  (IsCompl.of_eq (show principal x ⊓ principal xᶜ = ⊥ by
    rw [← prime_inf,inf_compl_eq_bot,prime_zero])
    (by rw [← prime_sup,sup_compl_eq_top,prime_top])).compl_eq.symm

theorem Realized.neg (k : Realized P) : Realized Pᶜ := by
  obtain ⟨x,rfl⟩ := k
  exact ⟨xᶜ,(principal_not _).symm⟩

theorem realized_small (h : ¬ Wide P) : Realized P := by
  by_cases n : P = ⊥
  · exact ⟨⊥,n.trans prime_zero.symm⟩
  obtain ⟨x,k,l⟩ := contains n
  have a : IsAtom P := by_contra fun m => h ⟨n,m⟩
  exact ⟨x,((a.le_iff_eq (mt zero_iff.mp k)).mp l).symm⟩

theorem one_sided (h : ¬TwoSided P) : Realized P := by
  by_cases k : Wide P
  · have t := (realized_small (P := Pᶜ) fun g => h ⟨k,g⟩).neg
    rwa [compl_compl] at t
  exact realized_small k

theorem principal_wide : Wide (principal x) ↔ Wide x := by
  refine ⟨fun k => ?_,respects_wide⟩
  obtain ⟨y,h,a⟩ := sample k
  exact h.up (principal_le_principal.mp a)

theorem realized_exposed (t : TwoSided P) (l : Realized P) :
    ∃ u : Loss B, Exposed u ∧ extent u = P := by
  obtain ⟨x,rfl⟩ := l
  have e := extent_forget (principal_wide.mp t.1)
  exact ⟨_,exposed.mpr (e.symm ▸ t),e⟩

variable {i : DedekindCut B ≃o DedekindCut C}

def Descends (i : DedekindCut B ≃o DedekindCut C) := ∀ p, Realized (i p) ↔ Realized p

theorem map_two (i : DedekindCut B ≃o DedekindCut C) :
    TwoSided (i P) ↔ TwoSided P := by
  rw [TwoSided,← map_not,map_wide,map_wide]
  rfl

theorem Acts.returns (t : Acts f i) (k : ∀ u, Exposed u → (Located (f u) ↔ Located u))
    (z : Realized P) : Realized (i P) := by
  by_cases l : TwoSided P
  · obtain ⟨u,a,rfl⟩ := realized_exposed l z
    rw [t u a,realized,k u a,← realized]
    exact z
  exact one_sided (mt (map_two i).mp l)

theorem Acts.symm (h : Symmetry f) (k : Acts f i) : Acts f.symm i.symm := by
  intro v t
  obtain ⟨u,rfl⟩ := f.surjective v
  rw [f.symm_apply_apply,← k _ ((h.visible _).mp t),i.symm_apply_apply]

theorem descent (h : Symmetry f) (k : Acts f i) :
    Descends i ↔ ∀ u, Exposed u → (Located (f u) ↔ Located u) := by
  refine ⟨fun a u b => by rw [← realized,← realized,← k _ b,a],fun l P =>
    ⟨fun t => ?_,k.returns l⟩⟩
  have r : ∀ v, Exposed v → (Located (f.symm v) ↔ Located v) := by
    intro v a
    rw [← l _ ((h.symm.visible v).mpr a),f.apply_symm_apply]
  have z := (k.symm h).returns r t
  rwa [i.symm_apply_apply] at z

#print axioms realized
#print axioms principal_not
#print axioms realized_small
#print axioms one_sided
#print axioms principal_wide
#print axioms realized_exposed
#print axioms Acts.returns
#print axioms Acts.symm
#print axioms descent

end Cuts

end Profiles

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
