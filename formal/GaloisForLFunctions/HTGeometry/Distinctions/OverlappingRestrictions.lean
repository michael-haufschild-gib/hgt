import GaloisForLFunctions.HTGeometry.Distinctions.LanguageCovers

/-!
# Overlapping restrictions that generate the original language

If two regions cover everything and their overlap remains
possible everywhere, the two independent inspections of those
regions already determine the original loss as their join.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

variable {a p q : B}

open scoped symmDiff

variable {f g : B → B}

theorem through_overlap (s : r ⊔ b = ⊤) (m : w.may (r ⊓ b) = ⊤)
    (i : (w.restrict r).Keeps x) (j : (w.restrict b).Keeps x) : w.Keeps x := by
  have k : w.may x ⊓ (r ⊓ b) ≤ x := by
    have e : w.may (x ⊓ r) ⊔ w.may (x ⊓ b) = w.may x := by
      rw [← alternative,← inf_sup_left,s,inf_top_eq]
    rw [← e,inf_sup_right]
    exact sup_le ((inf_le_inf_left _ inf_le_left).trans (cut_kept.mp i))
      ((inf_le_inf_left _ inf_le_right).trans (cut_kept.mp j))
  have t : w.may x ≤ w.may (x ⊓ r) ∧ w.may x ≤ w.may (x ⊓ b) := by
    have d : w.may (w.may x ⊓ (r ⊓ b)) = w.may x := by
      rw [inf_comm,(w.keeps_may _).restrict,m,top_inf_eq]
    exact ⟨d.ge.trans (w.mono (le_inf k (inf_le_of_right_le inf_le_left))),
      d.ge.trans (w.mono (le_inf k (inf_le_of_right_le inf_le_right)))⟩
  apply fixed.mpr
  have l : w.may x ⊓ (r ⊔ b) ≤ x := by
    rw [inf_sup_left]
    exact sup_le ((inf_le_inf_right r t.1).trans (cut_kept.mp i))
      ((inf_le_inf_right b t.2).trans (cut_kept.mp j))
  rwa [s,inf_top_eq] at l

theorem restrictions_cover (s : r ⊔ b = ⊤) (m : w.may (r ⊓ b) = ⊤) :
    Covers (w.restrict r) (w.restrict b) w :=
  ⟨w.restrict_le _,w.restrict_le _,fun _ _ k l => weaker.mpr fun x a =>
    through_overlap s m (weaker.mp k x a) (weaker.mp l x a)⟩

theorem crossing_impossible (h : AllCovers w) (d : Disjoint x y)
    (m : w.may (xᶜ ⊓ yᶜ) = ⊤) : Disjoint (w.may x) y := by
  have e : xᶜ ⊔ yᶜ = ⊤ := by rw [← compl_inf,d.eq_bot,compl_bot]
  have c := restrictions_cover e m
  rw [determines_union c (h _ _ c)]
  have i : (w.restrict xᶜ).Keeps x :=
    weaker.mp (w.restrict_region _) x (forget_keeps.mpr (.inr le_rfl))
  rw [i.eq,restrict_on d.le_compl_right]
  exact le_compl_iff_disjoint_right.mp (sup_le d.le_compl_right inf_le_right)

theorem fill (a : Disjoint x z) (b : Disjoint y z) (w : Loss B) :
    w.may ((x ⊓ w.may z)ᶜ ⊓ (y ⊓ w.may z)ᶜ) = ⊤ := by
  apply top_unique
  rw [← sup_compl_eq_top (x := w.may z)]
  exact sup_le (w.mono (le_inf (a.le_compl_left.trans (compl_le_compl inf_le_left))
    (b.le_compl_left.trans (compl_le_compl inf_le_left))))
    ((le_inf (compl_le_compl inf_le_right) (compl_le_compl inf_le_right)).trans (w.above _))

theorem all_covers : AllCovers w ↔ w.Binary := by
  refine ⟨fun h x y z d a b => ?_,Binary.covers⟩
  have m := crossing_impossible h (Disjoint.mono inf_le_left inf_le_left d) (fill a b w)
  rw [(w.keeps_may z).restrict] at m
  have k := (w.slide (w.may x ⊓ w.may z) (y ⊓ w.may z)).mp
    (by rw [((w.keeps_may x).meet (w.keeps_may z)).eq]; exact m)
  rw [(w.keeps_may z).restrict] at k
  rw [disjoint_iff,inf_right_comm]
  exact le_bot_iff.mp ((le_inf inf_le_left
    (le_inf inf_le_right (inf_le_of_left_le inf_le_right))).trans k.eq_bot.le)

theorem order_distributive : AllCovers w ↔ BooleanInterval w := by
  rw [all_covers,boolean_interval,binary]

end Loss

#print axioms Loss.through_overlap
#print axioms Loss.restrictions_cover
#print axioms Loss.crossing_impossible
#print axioms Loss.all_covers
#print axioms Loss.order_distributive

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
