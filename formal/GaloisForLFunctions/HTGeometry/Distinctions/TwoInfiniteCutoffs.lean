import GaloisForLFunctions.HTGeometry.Distinctions.FittingAnswers

/-!
# Two cutoffs on infinitely many questions

A closed table that allows every transposition and misses
a row consists of two independent initial segments, by
number of affirmative answers and by number of negative ones.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

namespace Rows

variable {Q : Type*} {a : Q → Set X} {i j l m p q : Q} {s t : Q → Q} {U V W : Set Q}

open Equiv

variable {b c n : ℕ}

def Cutoffs (a : Q → Set X) (b c : ℕ) :=
  ∀ U, Pattern a U ↔ U.encard < ↑b ∨ Uᶜ.encard < ↑c

theorem threshold (P : Set Q → Prop)
    (l : ∀ U : Set Q, U.Finite → P U → U.encard < ↑n)
    (p : ∀ U V : Set Q, U.Finite → P U → V.encard ≤ U.encard → P V) :
    ∃ k : ℕ, ∀ V : Set Q, V.encard < ↑k ↔ V.Finite ∧ P V := by
  let S := {m : ℕ | ∃ U : Set Q, U.Finite ∧ P U ∧ U.ncard = m}
  have j : S ⊆ Set.Iio n := by
    rintro m ⟨U,b,c,rfl⟩
    have e := l U b c
    rw [← b.cast_ncard_eq,ENat.coe_lt_coe] at e
    exact e
  by_cases a : S.Nonempty
  · obtain ⟨m,⟨U,b,c,rfl⟩,t⟩ := ((Set.finite_Iio n).subset j).exists_maximal a
    refine ⟨U.ncard + 1,fun V => ⟨fun e => ?_,fun ⟨d,f⟩ => ?_⟩⟩
    · have d := Set.finite_of_encard_le_coe e.le
      rw [← d.cast_ncard_eq,ENat.coe_lt_coe] at e
      refine ⟨d,p _ _ b c ?_⟩
      rw [← d.cast_ncard_eq,← b.cast_ncard_eq,ENat.coe_le_coe]
      omega
    rw [← d.cast_ncard_eq,ENat.coe_lt_coe]
    by_contra! z
    have g : V.ncard ≤ U.ncard := t (show V.ncard ∈ S from ⟨V,d,f,rfl⟩) (by omega)
    omega
  refine ⟨0,fun V => ⟨fun e => ?_,fun ⟨d,f⟩ => (a ⟨_,V,d,f,rfl⟩).elim⟩⟩
  have d := Set.finite_of_encard_le_coe e.le
  rw [← d.cast_ncard_eq,ENat.coe_lt_coe] at e
  omega

variable [Infinite Q]

theorem Symmetric.cutoffs (h : Symmetric a) (z : ClosedPatterns a)
    (m : ¬ Function.Surjective (row a)) : ∃ b c, Cutoffs a b c := by
  obtain ⟨n,t⟩ := h.bounded z m
  have k (U : Set Q) (f : U.Finite) : ¬ Uᶜ.encard < ↑n :=
    fun p => f.infinite_compl (Set.finite_of_encard_le_coe p.le)
  obtain ⟨b,r⟩ := threshold (n := n) (Pattern a)
    (fun U f p => (t _ p).resolve_right (k U f))
    (fun U V f p e => h.restrict z p e (by rw [f.infinite_compl.encard_eq]; exact le_top))
  obtain ⟨c,s⟩ := threshold (n := n) (fun U => Pattern a Uᶜ)
    (fun U f p => by
      have g := (t _ p).resolve_left (k U f)
      rwa [compl_compl] at g)
    (fun U V f p e => h.restrict z p (by rw [f.infinite_compl.encard_eq]; exact le_top)
      (by rwa [compl_compl,compl_compl]))
  refine ⟨b,c,fun U => ?_⟩
  rw [r,s,compl_compl]
  constructor
  · intro l
    exact (t _ l).elim (fun v => .inl ⟨Set.finite_of_encard_le_coe v.le,l⟩)
      (fun v => .inr ⟨Set.finite_of_encard_le_coe v.le,l⟩)
  exact fun y => y.elim And.right And.right

#print axioms threshold
#print axioms Symmetric.cutoffs

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
