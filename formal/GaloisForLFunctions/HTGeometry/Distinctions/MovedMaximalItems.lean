import GaloisForLFunctions.HTGeometry.Distinctions.FirstMovements

/-!
# Reading the exchanged items directly from a change

Consider the changed items whose patterns of affirmative
answers are maximal. For a first motion these form exactly
the minimal predicate selecting that motion.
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

variable {f₁ f₂ : B ≃o B} {t' : Item B ≃ family B}

namespace Changes

variable {X : Type*} {H : Set (Set X)} {P D : Set X} {φ ψ : X → X}

variable {A : Set (Item B)} {σ τ : Item B → Item B}

variable {Y : Type*} {K : Set (Set Y)} {α : Item B → Item C} {β : Item C → Item B}

def MaximalAnswer (H : Set (Set X)) (x : X) := ∀ y, Entails H x y → y = x

def ends (H : Set (Set X)) (φ : X → X) :=
  {x | MaximalAnswer H x ∧ φ x ≠ x}

theorem maximal : MaximalAnswer (family B) i ↔ IsAtom i.valᶜ := by
  constructor
  · intro k
    refine ⟨mt compl_eq_bot.mp i.property.2,fun x l => by_contra fun n => ?_⟩
    have t : i.val < xᶜ := by
      simpa only [compl_compl] using compl_lt_compl_iff_lt.mpr l
    let j : Item B := ⟨_,i.property.1.up t.le,mt compl_eq_top.mp n⟩
    have e := k j ((erasures B).order.mpr t.le)
    exact t.ne (congrArg Subtype.val e.symm)
  intro p j r
  have t : i.val ≤ j.val := (erasures B).order.mp r
  exact Subtype.ext (compl_inj_iff.mp ((p.le_iff_eq (mt compl_eq_bot.mp j.property.2)).mp
    (compl_le_compl t)))

theorem missing_max (h : Ample B) (p : IsAtom x) :
    MaximalAnswer (family B) (missing h p) := by
  rw [maximal]
  change IsAtom xᶜᶜ
  rwa [compl_compl]

theorem missing_moved (h : Ample B) (p : IsAtom x) :
    rename l (missing h p) = missing h p ↔ l x = x := by
  rw [Subtype.ext_iff]
  change l xᶜ = xᶜ ↔ _
  rw [map_not,compl_inj_iff]

theorem yes_maximal (p : IsAtom u) (k : i ∈ yes u) : MaximalAnswer (family B) i := by
  have h : Ample B := ⟨_,i.property⟩
  obtain ⟨x,y,a,b,n,rfl⟩ := Loss.minimal.mp p
  rw [reading_pair h a b n] at k
  rcases k with rfl|rfl
  · exact missing_max h a
  exact missing_max h b

theorem ends_eq (p : IsAtom u) (a : u.Binary) :
    ends (family B) (rename a.orderIso) = yes u := by
  ext i
  constructor
  · rintro ⟨k,n⟩
    apply always_in.mpr
    rcases (maximal.mp k).le_iff.mp (u.below i.valᶜ) with e|e
    · exact e
    have t : u.Keeps i.val := by
      simpa only [compl_compl] using (fixed_lower.mpr e).neg
    exact (n (Subtype.ext (stationary.mpr t))).elim
  intro r
  refine ⟨yes_maximal p r,fun e => ?_⟩
  have q : u.Keeps i.val := stationary.mp (congrArg Subtype.val e)
  exact i.property.2 (q.eq.symm.trans (yes_iff.mp r))

theorem FirstMove.predicate (k : FirstMove (family B) σ) :
    First (family B) (ends (family B) σ) ∧ Change (family B) (ends (family B) σ) σ := by
  have h := ample_of_move k.2.1
  obtain ⟨u,a,p,rfl⟩ := (first_move h).mp k
  rw [ends_eq p]
  exact ⟨(first_reading h).mpr ⟨_,p,rfl⟩,(first_local h p a).mpr rfl⟩

theorem FirstMove.two (k : FirstMove (family B) σ) : (ends (family B) σ).ncard = 2 := by
  have h := ample_of_move k.2.1
  obtain ⟨u,a,p,rfl⟩ := (first_move h).mp k
  rw [ends_eq p,two_readings h p]

theorem FirstMove.exchange (k : FirstMove (family B) σ) :
    Function.Involutive σ ∧ ∃ i j, i ≠ j ∧ ends (family B) σ = {i,j} ∧ σ i = j ∧ σ j = i := by
  have h := ample_of_move k.2.1
  obtain ⟨u,a,p,rfl⟩ := (first_move h).mp k
  rw [ends_eq p]
  obtain ⟨x,y,r,s,n,rfl⟩ := Loss.minimal.mp p
  refine ⟨fun _ => Subtype.ext ((forget (x ⊔ y)).reversal _),_,_,
    mt (missing_injective h r s).mp n,reading_pair h r s n,?_⟩
  have m := swaps h r s n (show Acts (assign a.orderIso) _ from ⟨a,rfl⟩)
  rwa [perm_assign] at m

#print axioms maximal
#print axioms ends_eq
#print axioms FirstMove.predicate
#print axioms FirstMove.two
#print axioms FirstMove.exchange

end Changes

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
