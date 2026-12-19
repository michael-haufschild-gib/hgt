import GaloisForLFunctions.HTGeometry.Distinctions.GraphSubstitution

/-!
# Restriction to any subset of inputs

Inserting idle changes into the unused positions induces an
operation on every subset. Its order and graph are precisely
the restrictions of the originals.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Synthesis

universe u

variable {I X Y : Type u} {F : I → X → X} {G : I → Y → Y}
  {f g : X → X} {q : X → Y} {x : X} {v w : List I} {i j : I}
variable {P : Scope I} {T : Rule P}

variable {J K : Type u} {π : J → I} {H : J → X → X} {D : J → Y → Y}

variable {e : I → J}

def pad (e : I → J) (F : I → X → X) (j : J) :=
  if h : ∃ i, e i = j then F h.choose else id

theorem pad_at (t : Function.Injective e) (F : I → X → X) (i : I) :
    pad e F (e i) = F i := by
  have h : ∃ j, e j = e i := ⟨i,rfl⟩
  rw [pad,dif_pos h,t h.choose_spec]

theorem pad_off (F : I → X → X) {j : J} (h : ¬ ∃ i, e i = j) : pad e F j = id :=
  dif_neg h

theorem pad_visible (e : I → J) (t : visible I X F) : visible J X (pad e F) := by
  apply observable_iff.mpr
  intro x y s
  apply observable_iff.mp t
  intro Q r
  apply s Q
  intro j _
  rw [pad]
  split
  · exact r _ (Set.mem_univ _)
  exact ⟨id,fun _ => Iff.rfl⟩

theorem apart (t : Function.Injective e) {a b : I} (n : a ≠ b) : e a ≠ e b :=
  fun q => n (t q)

theorem pad_single (t : Function.Injective e) (i : I) (f : X → X) :
    pad e (solo i f) = solo (e i) f := by
  funext j
  by_cases h : ∃ k, e k = j
  · obtain ⟨k,rfl⟩ := h
    rw [pad_at t]
    by_cases p : k = i
    · subst k; simp [solo]
    rw [solo,solo,if_neg p,if_neg (apart t p)]
  rw [pad_off _ h,solo,if_neg (fun a => h ⟨i,a.symm⟩)]

theorem pad_pair (t : Function.Injective e) (i j : I) (f : Two.{u} → Two.{u}) :
    pad e (pairInput i j f) = pairInput (e i) (e j) f := by
  funext k
  by_cases h : ∃ a, e a = k
  · obtain ⟨a,rfl⟩ := h
    rw [pad_at t]
    by_cases p : a = j
    · subst a; simp [pairInput,reset]
    by_cases q : a = i
    · subst a
      rw [pairInput,pairInput,reset,reset,if_neg p,if_neg (apart t p)]
      simp [solo]
    exact (outside f q p).trans (outside f (apart t q) (apart t p)).symm
  rw [pad_off _ h,outside f (fun a => h ⟨i,a.symm⟩) (fun a => h ⟨j,a.symm⟩)]

def restrictRule (e : I → J) (T : Good J) : Rule (visible I) :=
  fun X F h => T.val X (pad e F) (pad_visible e h)

theorem restrict_natural (e : I → J) (T : Good J) : Natural (restrictRule e T) := by
  intro X Y F G s t q r
  apply T.property.1
  intro j _ x
  rw [pad,pad]
  split
  · exact r _ (Set.mem_univ _) x
  rfl

theorem restrict_unit (t : Function.Injective e) (T : Good J) : Unital (restrictRule e T) := by
  intro X i f p
  have g := pad_single t i f
  have r : visible J X (solo (e i) f) := by rw [← g]; exact pad_visible _ p
  exact (spelled T (pad_visible e p)).trans ((congrArg (fun F => run F (spelling T.val)) g).trans
    ((spelled T r).symm.trans (T.property.2 _ _ _ r)))

def induced (t : Function.Injective e) (T : Good J) : Good I :=
  ⟨_,restrict_natural e T,restrict_unit t T⟩

theorem restricted_response (t : Function.Injective e) (T : Good J) (i j : I)
    (f : Two.{u} → Two.{u}) :
    response (induced t T) i j f = response T (e i) (e j) f :=
  congrFun (congrArg (onTwo T) (pad_pair t i j f)) R

theorem restriction (t : Function.Injective e) (T : Good J) (i j : I) :
    (precedes (induced t T) i j ↔ precedes T (e i) (e j)) ∧
    (joins (graph (induced t T)) i j ↔ joins (graph T) (e i) (e j)) := by
  rw [priority_probe,priority_probe,edge_probe,edge_probe,restricted_response,restricted_response,
    restricted_response]
  exact ⟨Iff.rfl,Iff.rfl⟩

#print axioms pad_single
#print axioms pad_pair
#print axioms restrict_natural
#print axioms restrict_unit
#print axioms restricted_response
#print axioms restriction

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
