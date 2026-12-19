import GaloisForLFunctions.HTGeometry.Distinctions.AssignmentAndReversal

/-!
# When does one matching condition suffice?

Avoiding the diagonal alone suffices just when the items
form an antichain. Symmetry alone suffices just when there
are no nonidentity implication-preserving reversals.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Readings

open Feasible

variable {S T : Set (Loss B)} {F : Set (Loss C)} {a p q m : B}

variable {i j k : Item B} {e : Item B ≃ Item C} {f : B ≃o C}

namespace Incidence

variable {g : Equiv.Perm (Item B)} {l : B ≃o B} {t : Item B ≃ family B}

theorem comparable (a : i ≤ j) : i ∉ row j := fun t =>
  no_diagonal j ((row_subset i j).mpr a ((transpose i j).mp t))

theorem exchange (a : i < j) : ∃ t : Item B ≃ family B,
    Avoids t ∧ t ≠ (matching B).toEquiv := by
  refine ⟨(Equiv.swap i j).trans (matching B).toEquiv,fun k => ?_,?_⟩
  · change k ∉ row (Equiv.swap i j k)
    by_cases m : k = i
    · subst k; rw [Equiv.swap_apply_left]; exact comparable a.le
    by_cases n : k = j
    · subst k; rw [Equiv.swap_apply_right]; exact mt (transpose j i).mp (comparable a.le)
    rw [Equiv.swap_apply_of_ne_of_ne m n]
    exact no_diagonal _
  intro e
  have m := congrArg (fun f : Item B ≃ family B => f i) e
  rw [Equiv.trans_apply,Equiv.swap_apply_left] at m
  exact a.ne ((matching B).injective m).symm

theorem coatom (c : ¬ ∃ i j : Item B, i < j) (i : Item B) : IsAtom i.valᶜ := by
  by_contra n
  have w : Wide i.valᶜ := ⟨mt compl_eq_bot.mp i.property.2,n⟩
  obtain ⟨p,q,a,b,d,e⟩ := Profiles.divisible.mp w
  have l : p < i.valᶜ := lt_of_le_of_ne (le_sup_left.trans e.le)
    (fun g => b (d.symm.eq_bot_of_le (le_sup_right.trans (e.le.trans g.ge))))
  have t : i.val < pᶜ := by
    simpa only [compl_compl] using compl_lt_compl_iff_lt.mpr l
  exact c ⟨i,⟨_,i.property.1.up t.le,mt compl_eq_top.mp a⟩,t⟩

theorem complete (c : ¬ ∃ i j : Item B, i < j) (m : i ≠ j) : i ∈ row j := by
  have a := coatom c j
  have b : ¬ i.val ≤ j.val := fun l => c ⟨_,_,lt_of_le_of_ne (show i ≤ j from l) m⟩
  have d : j.valᶜ ≤ i.val := (atom_membership a).mpr (by rwa [compl_compl])
  exact member.mpr (lt_of_le_of_ne d (fun e => i.property.1.2 (e ▸ a)))

theorem avoidance_only :
    (∃! t : Item B ≃ family B, Avoids t) ↔ ¬ ∃ i j : Item B, i < j := by
  constructor
  · rintro ⟨t,_,k⟩ ⟨i,j,a⟩
    obtain ⟨s,m,n⟩ := exchange a
    exact n ((k _ m).trans (k (matching B).toEquiv no_diagonal).symm)
  intro c
  refine ⟨(matching B).toEquiv,no_diagonal,fun s m => Equiv.ext fun i => ?_⟩
  have a : i = perm s i := by_contra fun n =>
    m i ((assignment s i) ▸ complete c n)
  exact Subtype.ext ((assignment s i).symm.trans (congrArg row a.symm))

theorem standard (B : Type*) [BooleanAlgebra B] :
    Acts (matching B).toEquiv ⊥ := by
  have c : (⊥ : Loss B).turn = id :=
    funext fun _ => stationary.mpr rfl
  have k := binary.mp (show Monotone (⊥ : Loss B).turn from c.symm ▸ monotone_id)
  refine ⟨k,Equiv.ext fun i => ?_⟩
  have g : rename k.orderIso i = i := Subtype.ext (congrFun c i.val)
  exact (congrArg (matching B) g).symm

theorem symmetry_only (h : Ample B) :
    (∃! t : Item B ≃ family B, Symmetric t) ↔ ∀ u : Loss B, u.Binary → u = ⊥ := by
  constructor
  · rintro ⟨t,_,k⟩ u b
    have c : Acts (assign b.orderIso) u := ⟨_,rfl⟩
    have e := (k _ c.symmetric).trans (k _ (standard B).symmetric).symm
    exact c.unique h (e.symm ▸ standard B)
  intro n
  refine ⟨_,(standard B).symmetric,fun s m => ?_⟩
  obtain ⟨u,⟨b,e⟩,_⟩ := (observation h).mp m
  obtain rfl := n u b
  obtain ⟨k,t⟩ := standard B
  exact e.trans t.symm

#print axioms exchange
#print axioms coatom
#print axioms complete
#print axioms avoidance_only
#print axioms standard
#print axioms symmetry_only

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
