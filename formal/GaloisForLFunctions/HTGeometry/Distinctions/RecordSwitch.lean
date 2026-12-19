import GaloisForLFunctions.HTGeometry.Distinctions.CutTests

/-!
# An incidence-preserving change to a family of cuts

Choose five different places o,a,b,c,d. Exchange the readings at
oa and ob precisely when c and d lie on different sides. This matters
only when a and b also lie on different sides. Every star and the
blank survive unchanged. All record sizes are preserved.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Records

variable {E X : Type*}

theorem toggle_exchange {x y : E} {r : Set E} (m : ¬(x ∈ r ↔ y ∈ r)) :
    toggle r {x,y} = Equiv.swap x y ⁻¹' r := by
  ext t
  rw [mem_toggle,Set.mem_preimage,Set.mem_insert_iff,Set.mem_singleton_iff]
  by_cases i : t = x
  · subst t; rw [Equiv.swap_apply_left]; tauto
  by_cases j : t = y
  · subst t; rw [Equiv.swap_apply_right]; tauto
  rw [Equiv.swap_apply_of_ne_of_ne i j]
  tauto

theorem exchange_size {x y : E} {r : Set E} (m : ¬(x ∈ r ↔ y ∈ r)) :
    (toggle r {x,y}).ncard = r.ncard := by
  rw [toggle_exchange m]
  exact (Set.ncard_image_of_injective _ (Equiv.swap x y).injective).symm.trans
    (congrArg Set.ncard (Set.image_preimage_eq _ (Equiv.swap x y).surjective))

structure Five (X : Type*) where
  o : X
  a : X
  b : X
  c : X
  d : X
  oa : o ≠ a
  ob : o ≠ b
  oc : o ≠ c
  od : o ≠ d
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

namespace Five
variable (t : Five X) (e : E ≃ Slot X)

def active (r : Set E) : Prop := link e t.ab ∈ r ∧ link e t.cd ∈ r

def window : Set E := {link e t.oa,link e t.ob}

def write (r : Set E) := if t.active e r then toggle r (t.window e) else r

def table := t.write e '' cuts e

theorem mark {x : E} :
    x ∈ t.window e ↔ x ∈ node e t.o ∧ (x ∈ node e t.a ∨ x ∈ node e t.b) := by
  constructor
  · rintro (rfl|k)
    · simp only [link_node]; tauto
    have r : x = link e t.ob := k
    subst x
    simp only [link_node]; tauto
  rintro ⟨i,j|j⟩
  · exact Or.inl (e.injective (by
      rw [link,e.apply_symm_apply]
      exact Subtype.ext (two_in (a := e x) t.oa i j)))
  exact Or.inr (show x = link e t.ob from e.injective (by
    rw [link,e.apply_symm_apply]; exact Subtype.ext (two_in (a := e x) t.ob i j)))

theorem window_left : link e t.ab ∉ t.window e := by
  rw [mark,link_node]
  exact fun h => h.1.elim t.oa t.ob

theorem window_right : link e t.cd ∉ t.window e := by
  rw [mark,link_node]
  exact fun h => h.1.elim t.oc t.od

theorem active_toggle (r : Set E) :
    t.active e (toggle r (t.window e)) ↔ t.active e r := by
  simp only [active,mem_toggle,t.window_left e,t.window_right e,iff_false,not_not]

theorem involution (r : Set E) : t.write e (t.write e r) = r := by
  unfold write
  by_cases h : t.active e r
  · rw [if_pos h,if_pos ((t.active_toggle e r).mpr h)]
    ext x; simp only [mem_toggle]; tauto
  rw [if_neg h,if_neg h]

theorem size {r : Set E} (i : r ∈ cuts e) : (t.write e r).ncard = r.ncard := by
  by_cases h : t.active e r
  · rw [write,if_pos h]
    exact exchange_size ((cut_parity e i t.oa t.ob t.ab).mp h.1)
  rw [write,if_neg h]

theorem inactive (p : X) : ¬t.active e (node e p) := by
  rw [active,link_node,link_node]
  rintro ⟨rfl|rfl,k⟩
  · exact k.elim t.ac t.ad
  exact k.elim t.bc t.bd

theorem fixed (p : X) : t.write e (node e p) = node e p :=
  if_neg (t.inactive e p)

theorem unchanged : t.write e ∅ = ∅ := if_neg fun k => k.1.elim

theorem zero : ∅ ∈ t.table e := ⟨_,blank e,t.unchanged e⟩

theorem star (p : X) : node e p ∈ t.table e := ⟨_,node_mem e p,t.fixed e p⟩

theorem count [Finite X] [Finite E] [Nonempty X] :
    Nat.card (t.table e) = 2 ^ (Nat.card X - 1) := by
  have w : Function.Injective (t.write e) := fun a b k =>
    (t.involution e a).symm.trans ((congrArg (t.write e) k).trans (t.involution e b))
  rw [table,Nat.card_coe_set_eq,Set.ncard_image_of_injective _ w,← Nat.card_coe_set_eq,
    cuts_count]

theorem no_extra [Finite X] [Finite E] [Nonempty X] {r : Set E} (h : Free (t.table e) r) :
    ∃ p, node e p = r := by
  obtain ⟨u,i,rfl⟩ := h.1
  have b := free_capacity (⟨_,h⟩ : Place (t.table e))
  change 2 ^ Nat.card (t.write e u) ≤ _ at b
  rw [Nat.card_coe_set_eq,t.size e i,t.count e] at b
  have w : u.Nonempty := by
    by_contra k
    rw [Set.not_nonempty_iff_eq_empty.mp k,t.unchanged e] at h
    exact h.2.1.elim fun _ v => v.elim
  obtain ⟨p,rfl⟩ := short_cut e i w ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b)
  exact ⟨p,(t.fixed e p).symm⟩

end Five

#print axioms toggle_exchange
#print axioms exchange_size
#print axioms Five.involution
#print axioms Five.size
#print axioms Five.fixed
#print axioms Five.zero
#print axioms Five.count
#print axioms Five.no_extra

end Records

end GaloisForLFunctions.HTGeometry.Distinctions
