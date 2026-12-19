import GaloisForLFunctions.HTGeometry.Distinctions.SmallRecoveryFamilies
import GaloisForLFunctions.HTGeometry.Distinctions.CutTests
import GaloisForLFunctions.HTGeometry.Distinctions.AtomicFamilyRecovery

/-!
# The endpoints of a minimal loss are its lost atoms

A step is defined solely by minimality in the loss order.
Taking its lost atoms gives a canonical equivalence with
two-element sets. A statement tests exactly the steps crossing
its two truth classes.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Elementary

open Loss Records

variable {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C] {x y z : B}

abbrev Point (B : Type*) [BooleanAlgebra B] := {x : B // IsAtom x}

abbrev Step (B : Type*) [BooleanAlgebra B] := {u : Loss B // IsAtom u}

variable {p q r s : Point B} {u v w : Step B} {S T : Set (Step B)}

def endpoints (u : Step B) : Set (Point B) := {p | ¬u.val.Keeps p.val}

def merge (n : p ≠ q) : Step B :=
  ⟨_,pair_loss p.property q.property (mt Subtype.ext n)⟩

theorem presentation (u : Step B) : ∃ p q : Point B, ∃ n : p ≠ q, u = merge n := by
  obtain ⟨x,y,a,b,n,e⟩ := Loss.minimal.mp u.property
  exact ⟨⟨x,a⟩,⟨y,b⟩,mt (congrArg Subtype.val) n,Subtype.ext e⟩

theorem merge_ends (n : p ≠ q) : endpoints (merge n) = {p,q} := by
  ext r
  change (¬ (forget (p.val ⊔ q.val)).Keeps r.val) ↔ r = p ∨ r = q
  rw [pair_keeps p.property q.property,r.property.le_iff_eq p.property.ne_bot,
    r.property.le_iff_eq q.property.ne_bot,← Subtype.ext_iff,← Subtype.ext_iff]
  constructor
  · intro k
    by_cases t : r = p
    · exact .inl t
    exact .inr (by_contra fun a => k (iff_of_false (Ne.symm t) (Ne.symm a)))
  rintro (rfl|rfl) k
  · exact n (k.mp rfl).symm
  exact n (k.mpr rfl)

theorem two_ends (u : Step B) : (endpoints u).ncard = 2 := by
  obtain ⟨p,q,n,rfl⟩ := presentation u
  rw [merge_ends,Set.ncard_pair n]

theorem determined : Function.Injective (endpoints (B := B)) := by
  intro u v t
  obtain ⟨p,q,n,rfl⟩ := presentation u
  obtain ⟨r,s,m,rfl⟩ := presentation v
  rw [merge_ends,merge_ends,Set.pair_eq_pair_iff] at t
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact Subtype.ext (congrArg forget (sup_comm _ _))

def positions (B : Type*) [BooleanAlgebra B] : Step B ≃ Slot (Point B) :=
  Equiv.ofBijective (fun u => ⟨endpoints u,two_ends u⟩)
    ⟨fun _ _ e => determined (congrArg Subtype.val e),by
      intro a
      obtain ⟨p,q,n,t⟩ := Set.ncard_eq_two.mp a.property
      exact ⟨merge n,Subtype.ext ((merge_ends n).trans t.symm)⟩⟩

theorem link_merge (n : p ≠ q) : link (positions B) n = merge n :=
  (positions B).symm_apply_eq.mpr (Subtype.ext (merge_ends n).symm)

theorem incidence : u ∈ node (positions B) p ↔ ¬u.val.Keeps p.val := Iff.rfl

def truth (x : B) : Set (Point B) := {p | p.val ≤ x}

theorem crosses (x : B) : u ∈ front (positions B) (truth x) ↔ ¬u.val.Keeps x := by
  apply every_link (positions B) _ u
  intro p q n
  rw [link_front,link_merge]
  exact not_congr (pair_keeps p.property q.property).symm

#print axioms presentation
#print axioms merge_ends
#print axioms two_ends
#print axioms determined
#print axioms positions
#print axioms link_merge
#print axioms incidence
#print axioms crosses

end Elementary

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
