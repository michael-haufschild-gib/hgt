import GaloisForLFunctions.HTGeometry.Distinctions.AritiesOfSteps

/-!
# Recovering atoms from anonymous families

The maximal failing families of elementary losses are stars.
At three or more atoms these stars recover the atoms exactly.
Families of three, with repetition allowed, decide all recovery.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Elementary

open Loss Records

variable {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C] {x y z : B}

variable {p q r s : Point B} {u v w : Step B} {S T : Set (Step B)}

def MaximalFailure (S : Set (Step B)) :=
  ¬Adequate S ∧ ∀ T, S ⊆ T → ¬Adequate T → T ⊆ S

theorem no_empty (a : Nonempty (Point B)) : ¬Adequate (∅ : Set (Step B)) :=
  (fails a).mpr ⟨a.some,fun _ h => h.elim⟩

theorem Adequate.nonempty (k : Adequate S) (a : Nonempty (Point B)) : S.Nonempty := by
  obtain ⟨u,h,_⟩ := k.covers a.some
  exact ⟨u,h⟩

theorem triple_test (a : Nonempty (Point B)) :
    Adequate S ↔ ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S, Adequate {u,v,w} := by
  constructor
  · intro k
    rcases (classification (k.nonempty a)).mp k with ⟨u,h,v,t,l⟩|⟨p,q,r,i,j,m,rfl⟩
    · refine ⟨u,h,v,t,v,t,(pair_adequate.mpr l).mono ?_⟩
      rintro _ (rfl|rfl)
      · exact .inl rfl
      exact .inr (.inl rfl)
    exact ⟨merge i,.inl rfl,merge j,.inr (.inl rfl),merge m,.inr (.inr rfl),triangle_ok i j m⟩
  rintro ⟨u,k,v,l,w,t,h⟩
  apply h.mono
  rintro _ (rfl|rfl|rfl)
  · exact k
  · exact l
  exact t

def star (p : Point B) := node (positions B) p

theorem incident : u ∈ star p ↔ p ∈ endpoints u := Iff.rfl

theorem star_inclusion (a : AtLeastThree (Point B)) :
    star p ⊆ star q ↔ p = q := by
  refine ⟨fun k => ?_,fun e => e ▸ le_rfl⟩
  obtain ⟨r,m,n⟩ := a.2 p q
  have t : p ∈ endpoints (merge m.symm) := by rw [merge_ends]; exact .inl rfl
  have b := incident.mp (k (incident.mpr t))
  rw [merge_ends] at b
  exact (b.resolve_right n.symm).symm

theorem star_maximal (a : AtLeastThree (Point B)) (p : Point B) :
    MaximalFailure (star p) := by
  refine ⟨(fails a.1).mpr ⟨p,le_rfl⟩,fun T k n => ?_⟩
  obtain ⟨q,l⟩ := (fails a.1).mp n
  have t := (star_inclusion (p := p) (q := q) a).mp (k.trans l)
  exact t.symm ▸ (show T ⊆ star q from l)

theorem all_maximal (a : AtLeastThree (Point B)) :
    MaximalFailure S ↔ ∃! p : Point B, star p = S := by
  constructor
  · intro k
    obtain ⟨p,t⟩ := (fails a.1).mp k.1
    have e := Set.Subset.antisymm (k.2 (star p) t (star_maximal a p).1) t
    exact ⟨p,e,fun q h => (star_inclusion a).mp (h.trans e.symm).le⟩
  rintro ⟨p,rfl,_⟩
  exact star_maximal a p

def recoveredPoints (a : AtLeastThree (Point B)) :
    Point B ≃ {S : Set (Step B) // MaximalFailure S} :=
  Equiv.ofBijective (fun p => ⟨star p,star_maximal a p⟩)
    ⟨fun _ _ e => (star_inclusion a).mp (congrArg Subtype.val e).le,by
      intro z
      obtain ⟨p,e,_⟩ := (all_maximal a).mp z.property
      exact ⟨p,Subtype.ext e⟩⟩

#print axioms triple_test
#print axioms star_inclusion
#print axioms star_maximal
#print axioms all_maximal
#print axioms recoveredPoints

end Elementary

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
