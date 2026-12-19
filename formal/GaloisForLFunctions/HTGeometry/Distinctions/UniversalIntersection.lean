import GaloisForLFunctions.HTGeometry.Distinctions.ArbitraryDisjointErasures

/-!
# An intrinsic criterion for simultaneous observations

Disjoint erasures between two sides of a cut force the
supremum of the target pieces. This recovers the crossing
criterion from pairwise intersection using original radii.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers Answers.Simultaneous DedekindCut Profiles.Cuts

universe v

variable {B : Type v} [BooleanAlgebra B] {u v w : Loss B} {x y r s : B}
  {P Q R : DedekindCut B} {a b c : Loss (DedekindCut B)}

variable {I : Type v} {p q : I → B} {d : B} {U V : Set B}

theorem sides (t : Packing p x) (k : Packing q xᶜ) :
    Pairwise fun i j => Disjoint (p i ⊔ q i) (p j ⊔ q j) := by
  have e (i j) : Disjoint (p i) (q j) :=
    Disjoint.mono (t.1 i).2 (k.1 j).2 disjoint_compl_right
  exact fun i j n => ((t.2 n).sup_right (e i j)).sup_left ((e j i).symm.sup_right (k.2 n))

theorem recover_join (t : Packing p x) (k : Packing q xᶜ)
    (h : ∀ y, u.Keeps y ↔ Respects (fun i => p i ⊔ q i) y) :
    IsLUB (Set.range q) (u.may x ⊓ xᶜ) := by
  constructor
  · rintro _ ⟨i,rfl⟩
    refine le_inf ?_ (k.1 i).2
    rcases (h _).mp (u.keeps_may x) i with l|l
    · exact le_sup_right.trans l
    have b := le_inf ((t.1 i).2.trans (u.above x)) (le_sup_left.trans l)
    exact ((t.1 i).1 (bot_unique (b.trans inf_compl_eq_bot.le))).elim
  intro y l
  have r : u.Keeps (x ⊔ y) := (h _).mpr fun i =>
    .inl (sup_le_sup (t.1 i).2 (l (Set.mem_range_self i)))
  exact with_alternative.mp (r.le.mpr le_sup_left)

theorem Erasures.crossing (h : Erasures B) : Crossing B := by
  intro I p q x t k
  obtain ⟨u,r⟩ := h I (fun i => p i ⊔ q i) (sides t k)
  exact ⟨_,recover_join t k r⟩

theorem crossing : PrincipalHelly B ↔ Crossing B :=
  ⟨fun h => h.erasures.crossing,fun k => k.solutions.helly.original⟩

theorem original_radii : Helly B ↔ PrincipalHelly B :=
  ⟨Helly.original,fun k => (crossing.mp k).solutions.helly⟩

theorem always_least : LeastSolutions B ↔ Helly B :=
  ⟨LeastSolutions.helly,fun k => (crossing.mp k.original).solutions⟩

theorem erasing : Erasures B ↔ Helly B :=
  ⟨fun h => h.crossing.solutions.helly,fun k => k.original.erasures⟩

#print axioms sides
#print axioms recover_join
#print axioms Erasures.crossing
#print axioms crossing
#print axioms original_radii
#print axioms always_least
#print axioms erasing

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
