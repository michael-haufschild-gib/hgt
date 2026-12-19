import GaloisForLFunctions.HTGeometry.Distinctions.SmallTables
import GaloisForLFunctions.HTGeometry.Distinctions.SwitchProjections

/-!
# Sharp transition in rigidity at five places

For every size at least five there are two saturated families on
the same slots with the same free rows and the same record sizes,
one closed under disagreement and one failing on two free rows. For
smaller nondegenerate families the minimum reach condition follows.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Records

namespace Five

variable {E X : Type*} (t : Five X) (e : E ≃ Slot X)

def bijection : cuts e ≃ t.table e where
  toFun r := ⟨t.write e r.val,_,r.property,rfl⟩
  invFun w := ⟨t.write e w.val,by
    obtain ⟨r,i,k⟩ := w.property
    rw [← k,t.involution]
    exact i⟩
  left_inv r := Subtype.ext (t.involution e r.val)
  right_inv r := Subtype.ext (t.involution e r.val)

theorem keeps_size (r : cuts e) : (t.bijection e r).val.ncard = r.val.ncard := t.size e r.property

def initial {k : ℕ} (h : 5 ≤ k) : Five (Fin k) where
  o := ⟨0,by omega⟩
  a := ⟨1,by omega⟩
  b := ⟨2,by omega⟩
  c := ⟨3,by omega⟩
  d := ⟨4,by omega⟩
  oa := fun j => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val j)
  ob := fun j => (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val j)
  oc := fun j => (by decide : (0 : ℕ) ≠ 3) (congrArg Fin.val j)
  od := fun j => (by decide : (0 : ℕ) ≠ 4) (congrArg Fin.val j)
  ab := fun j => (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val j)
  ac := fun j => (by decide : (1 : ℕ) ≠ 3) (congrArg Fin.val j)
  ad := fun j => (by decide : (1 : ℕ) ≠ 4) (congrArg Fin.val j)
  bc := fun j => (by decide : (2 : ℕ) ≠ 3) (congrArg Fin.val j)
  bd := fun j => (by decide : (2 : ℕ) ≠ 4) (congrArg Fin.val j)
  cd := fun j => (by decide : (3 : ℕ) ≠ 4) (congrArg Fin.val j)

end Five

theorem excess {E : Type*} [Finite E] {C : Set (Set E)} (z : ∅ ∈ C)
    (h : Saturated C) (n : ¬Optimal C) (p : Place C) :
    ∃ d ∈ p.val, count C - 1 < (reach p d).ncard := by
  by_contra k
  exact n ⟨z,h,p,fun d u => le_of_not_gt (fun g => k ⟨d,u,g⟩)⟩

theorem twins {k : ℕ} (h : 5 ≤ k) :
    ∃ A B : Set (Set (Slot (Fin k))), Optimal A ∧ count A = k ∧ ∅ ∈ B ∧
      Saturated B ∧ count B = k ∧ ¬Optimal B ∧ (∀ r, Free A r ↔ Free B r) ∧
      ∃ b : A ≃ B, ∀ a, (b a).val.ncard = a.val.ncard := by
  let t := Five.initial h
  let e := Equiv.refl (Slot (Fin k))
  letI : Nontrivial (Fin k) := ⟨t.o,t.a,t.oa⟩
  have m : Third (Fin k) := third_of_size (by rw [Nat.card_fin]; omega)
  refine ⟨_,_,cut_optimal e m,((cut_chart e).count_eq m).trans (Nat.card_fin _),
    t.zero e,t.saturated e m,((t.chart e).count_eq m).trans (Nat.card_fin _),
    t.not_optimal e,fun r => ?_,t.bijection e,t.keeps_size e⟩
  exact (free_iff e).trans ((t.chart e r).symm)

theorem threshold (k : ℕ) :
    (∀ (E : Type) [Finite E] [Nonempty E] (C : Set (Set E)), count C = k →
      ∅ ∈ C → Saturated C → Optimal C) ↔ k ≤ 4 := by
  constructor
  · intro g
    by_contra h
    obtain ⟨_,B,_,_,z,s,l,n,_⟩ := twins (show 5 ≤ k from Nat.lt_of_not_ge h)
    let t := Five.initial (show 5 ≤ k from Nat.lt_of_not_ge h)
    letI : Nonempty (Slot (Fin k)) := ⟨duo t.oa⟩
    exact n (g _ B l z s)
  intro u E _ _ C l z s
  exact s.automatic (l.trans_le u) z

#print axioms Five.bijection
#print axioms Five.keeps_size
#print axioms excess
#print axioms twins
#print axioms threshold

end Records

end GaloisForLFunctions.HTGeometry.Distinctions
