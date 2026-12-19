import GaloisForLFunctions.HTGeometry.Distinctions.TwoSelfIncidences

/-!
# Recovery from the diagonals alone

A single nonzero region missed by a collection of observers
yields a common self-mark. The region may have to be made
smaller, but that can be done uniformly for all the observers.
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

theorem shared (h : Ample B) (n : x ≠ ⊥) :
    ∃ i : Item B, ∀ t u, Acts t u → u.must x = ⊥ → i ∈ diagonal t := by
  by_cases z : x = ⊤
  · obtain ⟨i⟩ := inhabited.mpr h
    refine ⟨i,fun _ u _ v => (n ?_).elim⟩
    exact (show u.Keeps x from z.symm ▸ u.keeps_top).lower.symm.trans v
  by_cases a : IsAtom x
  · use missing h a
    rintro _ u ⟨b,rfl⟩ m
    rw [self_incidence]
    change Mark b.orderIso xᶜᶜ
    rw [compl_compl,atom_mark h a]
    exact fun k => n ((stationary.mp k).lower.symm.trans m)
  obtain ⟨p,q,b,c,d,e⟩ := Profiles.divisible.mp (show Wide x from ⟨n,a⟩)
  have l : p < x := lt_of_le_of_ne (le_sup_left.trans e.le)
    (fun k => c (d.symm.eq_bot_of_le (le_sup_right.trans (e.le.trans k.ge))))
  have f : xᶜ < pᶜ := compl_lt_compl_iff_lt.mpr l
  use ⟨pᶜ,Blocks.bigger (mt compl_eq_bot.mp z) f,mt compl_eq_top.mp b⟩
  rintro _ u ⟨k,rfl⟩ m
  rw [self_incidence]
  change Mark k.orderIso pᶜᶜ
  rw [compl_compl]
  have r : Disjoint (u.turn x) x := disjoint_iff.mpr ((u.turn_meet x).trans m)
  exact ⟨b,lt_of_le_of_lt ((binary.mpr k l.le).trans r.le_compl_right) f⟩

theorem recovered (h : Ample B) :
    Recovers S ↔ ¬ ∃ i : Item B, ∀ u ∈ S, i ∈ yes u := by
  refine ⟨fun k ⟨i,m⟩ => i.property.2 (common.mp k i.val (fun u t => m u t)),?_⟩
  intro t
  apply common.mpr
  intro x g
  by_contra n
  obtain ⟨i⟩ := inhabited.mpr h
  by_cases z : x = ⊥
  · subst x
    exact t ⟨i,fun u k => (n (u.keeps_bot.eq.symm.trans (g u k))).elim⟩
  by_cases a : IsAtom x
  · exact t ⟨i,fun u k => by rw [(on_atom a).mp (g u k)]; exact everything i⟩
  exact t ⟨⟨x,⟨z,a⟩,n⟩,g⟩

def Clear {X : Type*} {H : Set (Set X)} (A : Set (X ≃ H)) :=
  ¬ ∃ i, ∀ t ∈ A, i ∈ diagonal t

def losses (A : Set (Item B ≃ family B)) := {u | ∃ t ∈ A, Acts t u}

variable {A : Set (Item B ≃ family B)}

theorem recovery_from_diagonals (h : Ample B) (k : ∀ t ∈ A, Symmetric t) :
    Clear A ↔ Recovers (losses A) := by
  constructor
  · intro c
    apply recovery_iff.mpr
    intro x m
    by_contra n
    obtain ⟨i,p⟩ := shared h n
    apply c
    use i
    intro t g
    obtain ⟨u,b,_⟩ := (observation h).mp (k _ g)
    exact p t u b (m u ⟨_,g,b⟩)
  rintro g ⟨i,a⟩
  apply (recovered h).mp g
  use i
  rintro u ⟨t,r,e⟩
  exact e.subset (a t r)

theorem pair (h : Ample B) (a : Acts t u) (b : Acts t' v) :
    Disjoint (diagonal t) (diagonal t') ↔ u.Apart v := by
  rw [Set.disjoint_left,← recovery,separates]
  constructor
  · intro r x k l
    by_contra n
    obtain ⟨i,m⟩ := shared h n
    exact r (m _ _ a k) (m _ _ b l)
  intro k i p q
  exact i.property.2 (compl_eq_bot.mp
    (k i.valᶜ (always_in.mp (a.subset p)) (always_in.mp (b.subset q))))

#print axioms shared
#print axioms recovered
#print axioms recovery_from_diagonals
#print axioms pair

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
