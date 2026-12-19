import GaloisForLFunctions.HTGeometry.Distinctions.TwoSidedRegions

/-!
# Recovering two-sided supports from the compatibility relation

The zero loss is the unique loop. Discard zero and losses
with no nonzero partners. On the rest, reverse inclusion of the
sets of partners recovers the order of two-sided supports.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B C : Type*} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
  {u v w : Loss B} {x y r s : B}

namespace Profiles

def Visible (u : Loss B) := u ≠ ⊥ ∧ ∃ v : Loss B, v ≠ ⊥ ∧ u.Apart v

def Refines (u v : Loss B) := ∀ w, v.Apart w → u.Apart w

theorem visible : Visible u ↔ TwoSided u.support := by
  constructor
  · rintro ⟨n,v,m,a⟩
    exact ⟨support_wide n,(support_wide m).up (support_disjoint.mp a).le_compl_left⟩
  rintro ⟨s,t⟩
  refine ⟨fun n => s.1 (supported_exact.mpr n),_,wide.mpr t,support_disjoint.mpr ?_⟩
  rw [supported_region t]
  exact disjoint_compl_right

theorem neighbors (h : Visible v) : Refines u v ↔ u.support ≤ v.support := by
  constructor
  · intro k
    have e := supported_region (visible.mp h).2
    have t : v.Apart (forget v.supportᶜ) := support_disjoint.mpr (by
      rw [e]; exact disjoint_compl_right)
    have b := support_disjoint.mp (k _ t)
    rw [e] at b
    exact b.le_compl_right.trans (compl_compl _).le
  exact fun l _ b => support_disjoint.mpr (Disjoint.mono l le_rfl (support_disjoint.mp b))

theorem region_visible (r : Core B) : Visible (forget r.val) := by
  rw [visible,supported_region r.property.1]
  exact r.property

def Preserves (f : Loss B ≃ Loss C) := ∀ u v, (f u).Apart (f v) ↔ u.Apart v

variable {f : Loss B ≃ Loss C}

theorem Preserves.symm (h : Preserves f) : Preserves f.symm := by
  intro u v
  rw [← h,f.apply_symm_apply,f.apply_symm_apply]

theorem Preserves.zero (h : Preserves f) (u : Loss B) : f u = ⊥ ↔ u = ⊥ := by
  rw [← self_apart,← self_apart,h]

theorem Preserves.visible (h : Preserves f) (u : Loss B) : Visible (f u) ↔ Visible u := by
  refine ⟨fun ⟨n,v,m,k⟩ => ?_,fun ⟨n,v,m,k⟩ => ?_⟩
  · obtain ⟨v,rfl⟩ := f.surjective v
    exact ⟨mt (h.zero u).mpr n,v,mt (h.zero v).mpr m,(h _ _).mp k⟩
  exact ⟨mt (h.zero u).mp n,_,mt (h.zero v).mp m,(h _ _).mpr k⟩

theorem Preserves.refines (h : Preserves f) : Refines (f u) (f v) ↔ Refines u v := by
  refine ⟨fun t w l => (h _ _).mp (t (f w) ((h _ _).mpr l)),fun t z => ?_⟩
  obtain ⟨w,rfl⟩ := f.surjective z
  rw [h,h]
  exact t w

theorem Preserves.on_support (h : Preserves f) (t : Visible v) :
    (f u).support ≤ (f v).support ↔ u.support ≤ v.support := by
  rw [← neighbors ((h.visible _).mpr t),← neighbors t,h.refines]

theorem Preserves.same (h : Preserves f) (k : Visible u) (l : Visible v)
    (e : u.support = v.support) : (f u).support = (f v).support :=
  le_antisymm ((h.on_support l).mpr e.le) ((h.on_support k).mpr e.ge)

#print axioms visible
#print axioms neighbors
#print axioms region_visible
#print axioms Preserves.symm
#print axioms Preserves.zero
#print axioms Preserves.visible
#print axioms Preserves.refines
#print axioms Preserves.on_support
#print axioms Preserves.same

end Profiles

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
