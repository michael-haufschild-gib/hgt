import GaloisForLFunctions.HTGeometry.Distinctions.VisibleGaps

/-!
# Reading atomic membership through visible traces

Of the two pieces cut out of the larger endpoint of a gap by
a test and its negation, at least one is divisible. That trace
is visible. It records which answer the extra atom gives.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Profiles

variable {p q t : Core B} {e : Core B ≃o Core C}

def Cross (p q t : Core B) := ∃ v : Core B, v ≤ q ∧ v ≤ t ∧ ¬v ≤ p

theorem big_image (e : Core B ≃o Core C) (b : Wide (q.val ⊓ t.val)) :
    Wide ((e q).val ⊓ (e t).val) := by
  let s : Core B := ⟨_,b,q.property.2.up (compl_le_compl inf_le_left)⟩
  exact (e s).property.1.up (le_inf
    (e.monotone (show s ≤ q from inf_le_left)) (e.monotone (show s ≤ t from inf_le_right)))

theorem cross_map (e : Core B ≃o Core C) : Cross (e p) (e q) (e t) ↔ Cross p q t := by
  constructor
  · rintro ⟨s,l,m,n⟩
    obtain ⟨z,rfl⟩ := e.surjective s
    exact ⟨z,e.le_iff_le.mp l,e.le_iff_le.mp m,mt e.le_iff_le.mpr n⟩
  rintro ⟨s,l,m,n⟩
  exact ⟨_,e.monotone l,e.monotone m,mt e.le_iff_le.mp n⟩

theorem Gap.decides (g : Gap p q) (b : Wide (q.val ⊓ t.val)) :
    extra p q ≤ t.val ↔ Cross p q t := by
  constructor
  · intro h
    let s : Core B := ⟨_,b,q.property.2.up (compl_le_compl inf_le_left)⟩
    refine ⟨s,inf_le_left,inf_le_right,fun l => g.atom.1 ?_⟩
    have a : extra p q ≤ p.val := (le_inf inf_le_left h).trans l
    exact le_bot_iff.mp ((le_inf a inf_le_right).trans inf_compl_eq_bot.le)
  rintro ⟨z,l,m,n⟩
  have k : extra p z ≠ ⊥ := fun h => n (without.mpr h)
  have j := (g.atom.le_iff_eq k).mp (inf_le_inf_right _ l)
  exact j.ge.trans (inf_le_of_left_le m)

theorem Gap.transport_big (g : Gap p q) (e : Core B ≃o Core C) (b : Wide (q.val ⊓ t.val)) :
    extra (e p) (e q) ≤ (e t).val ↔ extra p q ≤ t.val := by
  rw [(g.transfer e).decides (big_image e b),g.decides b,cross_map]

theorem Gap.membership (g : Gap p q) (h : Dual e) (t : Core B) :
    extra (e p) (e q) ≤ (e t).val ↔ extra p q ≤ t.val := by
  rcases side_wide (show p.val < q.val from g.1) p.property.1 t.val with b|b
  · exact g.transport_big e b
  have k := g.transport_big (t := flip t) e b
  rw [h] at k
  rw [atom_membership (g.transfer e).atom,atom_membership g.atom,
    le_compl_iff_le_compl,le_compl_iff_le_compl (a := t.val)]
  exact not_congr k

theorem Gap.lower (g : Gap p q) (h : Dual e) (t : Core B) :
    (e t).val ≤ (extra (e p) (e q))ᶜ ↔ t.val ≤ (extra p q)ᶜ := by
  have k := g.membership h (flip t)
  rw [h] at k
  exact le_compl_iff_le_compl.trans (k.trans le_compl_iff_le_compl)

#print axioms big_image
#print axioms cross_map
#print axioms Gap.decides
#print axioms Gap.transport_big
#print axioms Gap.membership
#print axioms Gap.lower

end Profiles

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
