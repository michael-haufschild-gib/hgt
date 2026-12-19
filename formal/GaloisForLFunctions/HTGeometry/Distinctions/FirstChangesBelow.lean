import GaloisForLFunctions.HTGeometry.Distinctions.MovedMaximalItems

/-!
# Which motions contain an elementary change?

An admissible map has a minimal nonidentity map below it if
and only if it moves a maximal affirmative profile. No global
atomicity hypothesis enters this test.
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

theorem smaller_at (h : Ample B) (p : IsAtom x) (t : l x ≠ x) :
    ∃ σ, FirstMove (family B) σ ∧ moved σ ⊆ moved (rename l) ∧
      missing h p ∈ ends (family B) σ := by
  have q := (l.isAtom_iff _).mpr p
  have k := pair_loss p q t.symm
  have a := elementary_binary k
  refine ⟨_,(first_move h).mpr ⟨_,a,k,rfl⟩,(comparison h).mpr ?_,?_⟩
  · intro y e
    apply stationary.mpr
    rw [pair_keeps p q]
    exact (show l x ≤ l y ↔ x ≤ y from l.le_iff_le).symm.trans (by rw [e])
  rw [ends_eq k,reading_pair h p q t.symm]
  exact .inl rfl

theorem decomposed (m : Admissible (family B) σ) :
    i ∈ ends (family B) σ ↔
      ∃ τ, FirstMove (family B) τ ∧ moved τ ⊆ moved σ ∧ i ∈ ends (family B) τ := by
  constructor
  · rintro ⟨p,n⟩
    have h : Ample B := ⟨_,i.property⟩
    obtain ⟨l,rfl⟩ := realize h m
    have x := maximal.mp p
    have z : missing h x = i := Subtype.ext (compl_compl _)
    rw [← z] at n ⊢
    exact smaller_at h x (mt (missing_moved h x).mpr n)
  rintro ⟨_,_,k,p,t⟩
  exact ⟨p,k (show i ∈ moved _ from t)⟩

theorem first_below (m : Admissible (family B) σ) :
    (∃ τ, FirstMove (family B) τ ∧ moved τ ⊆ moved σ) ↔ (ends (family B) σ).Nonempty := by
  constructor
  · rintro ⟨τ,k,l⟩
    obtain ⟨_,i,j,_,r,_⟩ := k.exchange
    exact ⟨i,(decomposed m).mpr ⟨τ,k,l,by rw [r]; exact .inl rfl⟩⟩
  rintro ⟨i,p⟩
  obtain ⟨τ,k,l,_⟩ := (decomposed m).mp p
  exact ⟨τ,k,l⟩

theorem atomic_first [IsAtomic B] (m : Admissible (family B) σ) (n : σ ≠ id) :
    ∃ τ, FirstMove (family B) τ ∧ moved τ ⊆ moved σ := by
  have h := ample_of_move n
  obtain ⟨u,a,b,c⟩ := smaller_involution m n
  obtain ⟨v,p,l⟩ := (isAtomic_iff _ |>.mp (atomic_loss.mpr (inferInstance : IsAtomic B)) u).resolve_left b
  have k := elementary_binary p
  exact ⟨_,(first_move h).mpr ⟨_,k,p,rfl⟩,((binary_comparison h k a).mpr l).trans c⟩

theorem entire_test (h : Ample B) :
    (∀ σ, Admissible (family B) σ → σ ≠ id →
      ∃ τ, FirstMove (family B) τ ∧ moved τ ⊆ moved σ) ↔
    ∀ l : B ≃o B, (∀ x, IsAtom x → l x = x) → ∀ x, l x = x := by
  constructor
  · intro k l m
    apply (renamed_identity h).mp
    by_contra n
    obtain ⟨i,p,r⟩ := (first_below (rename_ok l)).mp (k _ (rename_ok l) n)
    have x := maximal.mp p
    have z : missing h x = i := Subtype.ext (compl_compl _)
    exact r (z ▸ (missing_moved (l := l) h x).mpr (m _ x))
  intro k σ m n
  obtain ⟨l,rfl⟩ := realize h m
  have e : ¬ ∀ x, IsAtom x → l x = x :=
    fun r => n ((renamed_identity h).mpr (k l r))
  obtain ⟨x,g⟩ := not_forall.mp e
  obtain ⟨a,t⟩ := Classical.not_imp.mp g
  obtain ⟨τ,b,d,_⟩ := smaller_at h a t
  exact ⟨τ,b,d⟩

#print axioms smaller_at
#print axioms decomposed
#print axioms first_below
#print axioms atomic_first
#print axioms entire_test

end Changes

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
