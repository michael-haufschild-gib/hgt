import GaloisForLFunctions.HTGeometry.Distinctions.RestoringStatements

/-!
# Recovering the incidence of statements and languages

A language retains x precisely when it lies below the least
common coarsening of the two operations forgetting everything
on x and on its complement. Thus the reconstructed statements
carry their original incidence with every language.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

theorem map_not (e : B ≃o C) (x : B) : e xᶜ = (e x)ᶜ :=
  (IsCompl.of_eq (show e x ⊓ e xᶜ = ⊥ by rw [← e.map_inf,inf_compl_eq_bot,e.map_bot])
    (by rw [← e.map_sup,sup_compl_eq_top,e.map_top])).compl_eq.symm

theorem map_wide (e : B ≃o C) : Wide (e x) ↔ Wide x := by
  rw [Wide,Wide,← e.map_bot,Ne,e.injective.eq_iff,e.isAtom_iff]

theorem forget_top (u : Loss B) : u ≤ forget ⊤ :=
  under_forget.mpr fun _ => le_top

theorem forget_zero : forget x = ⊥ ↔ ¬Wide x := by
  rw [← wide,not_ne_iff]

theorem forget_cut (u : Loss B) (x : B) :
    u.Keeps x ↔ ∀ v, forget x ≤ v → forget xᶜ ≤ v → u ≤ v := by
  constructor
  · intro k v h l
    have a := retain_greatest.mpr ⟨forget_top u,k⟩
    exact a.trans (((forget ⊤ : Loss B).restrict_apart x).order.mpr
      ⟨(restrict_region _ _).trans h,(restrict_region _ _).trans l⟩)
  intro t
  have p : (forget x).Keeps x := forget_keeps.mpr (.inl le_rfl)
  have q : (forget xᶜ).Keeps x := forget_keeps.mpr (.inr le_rfl)
  exact (retain_greatest.mp (t ((forget ⊤).retain x)
    (retain_greatest.mpr ⟨forget_top _,p⟩) (retain_greatest.mpr ⟨forget_top _,q⟩))).2

def Transports (i : Loss B ≃o Loss C) (e : B ≃o C) := ∀ x, i (forget x) = forget (e x)

variable {i : Loss B ≃o Loss C} {e : B ≃o C}

theorem Transports.keeps (h : Transports i e) (u : Loss B) (x : B) :
    (i u).Keeps (e x) ↔ u.Keeps x := by
  rw [forget_cut,forget_cut,← map_not e,← h _,← h _]
  constructor
  · exact fun t v a b => i.le_iff_le.mp (t _ (i.monotone a) (i.monotone b))
  intro t w
  obtain ⟨v,rfl⟩ := i.surjective w
  exact fun a b => i.monotone (t _ (i.le_iff_le.mp a) (i.le_iff_le.mp b))

theorem Transports.may (h : Transports i e) (u : Loss B) (x : B) :
    (i u).may (e x) = e (u.may x) := by
  refine le_antisymm (((h.keeps _ _).mpr (u.keeps_may _)).le.mpr (e.monotone (u.above _))) ?_
  obtain ⟨y,m⟩ := e.surjective ((i u).may (e x))
  have t := (i u).keeps_may (e x)
  have k := (i u).above (e x)
  rw [← m] at t k ⊢
  exact e.monotone (((h.keeps _ _).mp t).le.mpr (e.le_iff_le.mp k))

theorem Transports.must (h : Transports i e) (u : Loss B) (x : B) :
    (i u).must (e x) = e (u.must x) := by
  rw [Loss.must,← map_not e,h.may,← map_not e]
  rfl

theorem Transports.turn (h : Transports i e) (u : Loss B) (x : B) :
    (i u).turn (e x) = e (u.turn x) := by
  rw [Loss.turn,h.may,h.must,← map_not e,← e.map_inf,← e.map_sup]
  rfl

def recover (h : Ample B) (i : Loss B ≃o Loss C) := h.lift (regional i)

theorem recover_forget (h : Ample B) (i : Loss B ≃o Loss C) : Transports i (recover h i) := by
  intro x
  by_cases p : Wide x
  · rw [recover,h.lift_wide _ p]
    exact (regional_eq i ⟨x,p⟩).symm
  rw [forget_zero.mpr p,i.map_bot,forget_zero.mpr (mt (map_wide _).mp p)]

#print axioms map_wide
#print axioms forget_cut
#print axioms Transports.keeps
#print axioms Transports.may
#print axioms Transports.must
#print axioms Transports.turn
#print axioms recover_forget

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
