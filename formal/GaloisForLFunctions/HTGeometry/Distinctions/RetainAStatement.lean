import GaloisForLFunctions.HTGeometry.Distinctions.ProductIntervals

/-!
# The largest subloss retaining one extra statement

Split the region by the prescribed statement, then restrict
the original loss separately on its two sides. This computes
the strongest loss below the given one still retaining that
statement.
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

theorem confined (s : u ≤ forget x) (t : v ≤ forget y) (d : Disjoint x y) : Apart u v :=
  fun a b => Disjoint.mono (under_forget.mp s a) (under_forget.mp t b) d

theorem restrict_apart (w : Loss B) (x : B) : Apart (w.restrict x) (w.restrict xᶜ) :=
  confined (w.restrict_region _) (w.restrict_region _) disjoint_compl_right

def retain (w : Loss B) (x : B) := (w.restrict_apart x).combine

theorem retain_le (w : Loss B) (x : B) : w.retain x ≤ w :=
  (w.restrict_apart x).order.mpr ⟨w.restrict_le _,w.restrict_le _⟩

theorem retain_keeps (w : Loss B) (x : B) : (w.retain x).Keeps x :=
  common_keeps.mpr
    ⟨weaker.mp (w.restrict_region x) x (forget_keeps.mpr (.inl le_rfl)),
      weaker.mp (w.restrict_region xᶜ) x (forget_keeps.mpr (.inr le_rfl))⟩

theorem cut_bound (l : u ≤ w) (k : u.Keeps r) (x : B) :
    u.may (x ⊓ r) ≤ (w.restrict r).may x := by
  change _ ≤ cut w r x
  exact le_sup_of_le_right (le_inf (order.mp l _) (k.le.mpr inf_le_right))

theorem retain_greatest : u ≤ w.retain x ↔ u ≤ w ∧ u.Keeps x := by
  refine ⟨fun h => ⟨h.trans (w.retain_le _),weaker.mp h _ (w.retain_keeps x)⟩,?_⟩
  rintro ⟨l,k⟩
  have d := w.restrict_apart x
  apply order.mpr
  intro y
  have e := u.alternative (y ⊓ x) (y ⊓ xᶜ)
  rw [split_at] at e
  rw [e]
  exact sup_le ((cut_bound l k y).trans (order.mp d.left.le _))
    ((cut_bound l k.neg y).trans (order.mp d.right.le _))

theorem retain_mono (l : u ≤ w) (x : B) : u.retain x ≤ w.retain x :=
  retain_greatest.mpr ⟨(u.retain_le x).trans l,u.retain_keeps x⟩

theorem retain_same : u.retain x = u ↔ u.Keeps x :=
  ⟨fun e => e ▸ u.retain_keeps x,fun h => le_antisymm (u.retain_le x)
    (retain_greatest.mpr ⟨le_rfl,h⟩)⟩

theorem retain_commute (w : Loss B) (x y : B) :
    (w.retain x).retain y = (w.retain y).retain x := by
  apply le_antisymm <;> rw [retain_greatest,retain_greatest]
  · have t := retain_greatest.mp (show (w.retain x).retain y ≤ _ from le_rfl)
    exact ⟨⟨t.1.trans (w.retain_le x),t.2⟩,weaker.mp t.1 _ (w.retain_keeps x)⟩
  have t := retain_greatest.mp (show (w.retain y).retain x ≤ _ from le_rfl)
  exact ⟨⟨t.1.trans (w.retain_le y),t.2⟩,weaker.mp t.1 _ (w.retain_keeps y)⟩

end Loss

#print axioms Loss.confined
#print axioms Loss.restrict_apart
#print axioms Loss.retain_le
#print axioms Loss.retain_keeps
#print axioms Loss.cut_bound
#print axioms Loss.retain_greatest
#print axioms Loss.retain_mono
#print axioms Loss.retain_same
#print axioms Loss.retain_commute

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
