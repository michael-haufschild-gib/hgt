import GaloisForLFunctions.HTGeometry.Distinctions.BlockDirections

/-!
# A branching family from a sequence of observations

Start with a binary question and refine each answer class strictly
at every step. A vertex reads the next observation within one class
and identifies its entire exterior. All comparisons between levels
are recovered from the observed classes.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations.Blocks

open Records Laws

namespace Hierarchy

variable {X : Type*} {L : ℕ → Setoid X} {n m : ℕ} {x y z : X}

def Splits (L : ℕ → Setoid X) : Prop :=
  L 0 ≠ ⊤ ∧ Narrow (L 0) ∧ ∀ x, StrictAnti (fun n => cell (L n) x)

/-- A local question with one additional answer for its exterior. -/
def localRead (L : ℕ → Setoid X) (n : ℕ) (x : X) (y : X) : Option (Set X) :=
  if L n x y then some (cell (L (n+1)) y) else none

abbrev vertex (L : ℕ → Setoid X) (n : ℕ) (x : X) := Setoid.ker (localRead L n x)

def tree (L : ℕ → Setoid X) := {s | ∃ n x, vertex L n x = s}

theorem vertex_mem (L : ℕ → Setoid X) (n : ℕ) (x : X) : vertex L n x ∈ tree L :=
  ⟨n,x,rfl⟩

theorem vertex_eq (k : L n x y) : vertex L n x = vertex L n y := by
  have t : localRead L n x = localRead L n y := by
    funext z
    have h : L n x z ↔ L n y z := Set.ext_iff.mp (cell_eq k) z
    simp only [localRead,h]
  rw [vertex,vertex,t]

theorem outside (k : ¬L n x y) : cell (vertex L n x) y = (cell (L n) x)ᶜ := by
  ext z
  change localRead L n x y = localRead L n x z ↔ ¬ L n x z
  rw [localRead,localRead,if_neg k]
  by_cases i : L n x z
  · rw [if_pos i]; exact iff_of_false (fun e => nomatch e) (fun j => j i)
  rw [if_neg i]; exact iff_of_true rfl i

namespace Splits
variable (h : Splits L)
include h

theorem mono (l : n ≤ m) (i : L m x y) : L n x y := (h.2.2 x).antitone l i

theorem inside (k : L n x y) : cell (vertex L n x) y = cell (L (n+1)) y := by
  ext z
  change localRead L n x y = localRead L n x z ↔ L (n+1) y z
  rw [localRead,localRead,if_pos k]
  by_cases i : L n x z
  · rw [if_pos i,Option.some.injEq]
    exact ⟨fun w => (show z ∈ cell (L (n+1)) y by rw [w]; exact self _ _),cell_eq⟩
  rw [if_neg i]
  exact iff_of_false (fun e => nomatch e) (fun j => i ((L n).trans k (h.mono (Nat.le_succ _) j)))

theorem away (x : X) : ∃ y, ¬L 0 x y := by
  by_contra k
  apply h.1
  apply cell_full (x := x) |>.mp
  exact Set.eq_univ_of_forall fun y => by_contra fun l => k ⟨y,l⟩

theorem beyond (n : ℕ) (x : X) : ∃ y, ¬L n x y := by
  obtain ⟨y,k⟩ := h.away x
  exact ⟨y,fun j => k (h.mono (Nat.zero_le _) j)⟩

theorem divided (n : ℕ) (x : X) : ∃ y, L n x y ∧ ¬L (n+1) x y :=
  Set.not_subset.mp ((h.2.2 x (Nat.lt_succ_self n)).not_ge)

theorem back (n : ℕ) (x : X) : Has (vertex L n x) (cell (L n) x)ᶜ := by
  obtain ⟨y,k⟩ := h.beyond n x
  exact ⟨y,outside k⟩

theorem root (k : ¬L 0 x y) : (cell (L 0) y)ᶜ = cell (L 0) x := by
  ext z
  change ¬L 0 y z ↔ L 0 x z
  rw [Maps.narrow_triangle h.2.1 x y z]
  tauto

theorem forward (n : ℕ) (x : X) : Used (tree L) (cell (L n) x) := by
  cases n with
  | zero =>
    obtain ⟨y,k⟩ := h.away x
    exact ⟨_,vertex_mem L 0 y,h.root k ▸ h.back 0 y⟩
  | succ n => exact ⟨_,vertex_mem L n x,x,h.inside ((L n).refl x)⟩

theorem proper (n : ℕ) (x : X) : ¬Narrow (vertex L n x) := by
  intro k
  obtain ⟨y,i,j⟩ := h.divided n x
  obtain ⟨z,l⟩ := h.beyond n x
  have a (u v : X) (w : L n x u) (t : ¬L n x v) : ¬vertex L n x u v := by
    intro e
    have g : v ∈ cell (L (n+1)) u := by rw [← h.inside w]; exact e
    exact t ((L n).trans w (h.mono (Nat.le_succ n) g))
  rcases k x y z with u|u|u
  · apply j
    change y ∈ cell (L (n+1)) x
    rw [← h.inside ((L n).refl x)]
    exact u
  · exact a _ _ i l u
  exact a _ _ ((L n).refl _) l u

theorem complement (n : ℕ) (x y : X) : Used (tree L) (cell (vertex L n x) y)ᶜ := by
  by_cases k : L n x y
  · rw [h.inside k]
    exact ⟨_,vertex_mem L (n+1) y,h.back _ _⟩
  rw [outside k,compl_compl]
  exact h.forward _ _

end Splits

#print axioms outside
#print axioms Splits.inside
#print axioms Splits.divided
#print axioms Splits.back
#print axioms Splits.root
#print axioms Splits.forward
#print axioms Splits.proper
#print axioms Splits.complement

end Hierarchy

end Observations.Blocks

end GaloisForLFunctions.HTGeometry.Distinctions
