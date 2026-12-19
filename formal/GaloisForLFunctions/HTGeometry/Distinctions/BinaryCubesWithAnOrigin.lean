import GaloisForLFunctions.HTGeometry.Distinctions.FromWeightsToGroups

/-!
# All minimum differences on the binary answer table

A chosen occupied row and its sign, together with the unlabelled groups,
give unique parameters for every minimum difference.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast.Binary

open Finset Gap

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
  {P Q : Set (Set V)} {A B C : Set V} {i j : V}
  {x y o : Finset V} {z : Finset V → ℤ}
  {D E : Set P} {a b : ℤ}

/-- Signed differences at the exact minimum for order d. -/
def firsts (V : Type*) [Fintype V] (d : ℕ) : Set (Finset V → ℤ) :=
  {z | Quiet probe z d ∧ volume z = 2^d}

def arrangements (V : Type*) (d : ℕ) := {P : Set (Set V) | Packing P ∧ P.ncard = d}

omit [DecidableEq V] in
theorem minimum (h : z ∈ firsts V d) :
    ∃ A, A.ncard = d ∧ Tight probe z A ∧ ∀ x ∈ occupied z, (z x).natAbs = 1 := by
  have s : small z d := by
    rw [small,h.2]
    have p := Nat.two_pow_pos d
    omega
  have n : z ≠ 0 := by
    rintro rfl
    have g := h.2
    simp [volume] at g
    exact (Nat.two_pow_pos d).ne g
  have sep : SeparateOn probe (occupied z) := fun x _ y _ g => Finset.ext fun i => g i
  obtain ⟨A,g,t,_,l⟩ := h.1.all s sep n
  exact ⟨A,g,t,l⟩

omit [DecidableEq V] in
theorem locations (h : z ∈ firsts V d) : (occupied z).ncard = 2^d := by
  obtain ⟨A,rfl,t,_⟩ := minimum h
  exact t.2.1

theorem Packing.minimum (p : Packing P) (o : Finset V) (g : a.natAbs = 1) :
    painted P o a ∈ firsts V P.ncard := by
  have n : a ≠ 0 := by omega
  refine ⟨p.quiet _ _,?_⟩
  rw [← p.size o n,Gap.count,volume]
  apply sum_congr rfl
  intro x _
  by_cases h : x ∈ occupied (painted P o a)
  · rw [if_pos h]
    rw [support _ _ n] at h
    obtain ⟨D,rfl⟩ := h
    rw [p.value]
    split <;> simp [g]
  rw [if_neg h,show painted P o a x = 0 from not_not.mp h]
  rfl

theorem data_of_minimum (h : z ∈ firsts V d) (b : o ∈ occupied z) :
    diagram z ∈ arrangements V d ∧ (z o).natAbs = 1 ∧ painted (diagram z) o (z o) = z := by
  obtain ⟨A,e,t,l⟩ := minimum h
  rw [recover_diagram t b]
  exact ⟨⟨groups t,(how_many t).trans e⟩,l _ b,recover_weights t b⟩

theorem classification (z : Finset V → ℤ) (o : Finset V) (d : ℕ) :
    z ∈ firsts V d ∧ o ∈ occupied z ↔
    ∃ P ∈ arrangements V d, ∃ a : ℤ, a.natAbs = 1 ∧ painted P o a = z := by
  constructor
  · rintro ⟨h,b⟩
    obtain ⟨e,c,g⟩ := data_of_minimum h b
    exact ⟨_,e,_,c,g⟩
  rintro ⟨P,⟨p,rfl⟩,a,g,rfl⟩
  refine ⟨p.minimum o g,?_⟩
  change painted P o a o ≠ 0
  rw [p.base]
  omega

/-- Recover both weight and groups even if the representative groups were unnamed. -/
theorem unique_parameters (h : P ∈ arrangements V d) (g : a.natAbs = 1) (o : Finset V) :
    diagram (painted P o a) = P ∧ painted P o a o = a :=
  ⟨h.1.recover (support P o (by omega)),h.1.base o a⟩


omit [DecidableEq V] in
/-- Complete intervention test on an unlabelled diagram. -/
theorem detect_groups (h : z ∈ firsts V d) (B : Set V) :
    Detects probe z B ↔ Meets B (diagram z) := by
  classical
  obtain ⟨A,_,t,_⟩ := minimum h
  obtain ⟨o,a⟩ := t.nonempty
  rw [recover_diagram t a,t.all_detectors]
  constructor
  · intro k u
    obtain ⟨v,e⟩ := u.property
    obtain ⟨i,l,r⟩ := k v
    exact ⟨i,l,by rw [← e]; exact r⟩
  exact fun k v => k (label z v)

#print axioms detect_groups
#print axioms minimum
#print axioms locations
#print axioms Packing.minimum
#print axioms data_of_minimum
#print axioms classification
#print axioms unique_parameters

end Contrast.Binary

end GaloisForLFunctions.HTGeometry.Distinctions
