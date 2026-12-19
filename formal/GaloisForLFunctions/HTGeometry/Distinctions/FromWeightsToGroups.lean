import GaloisForLFunctions.HTGeometry.Distinctions.FromGroupsToWeights

/-!
# Reading back every group and sign

A least detector picks one site per nonconstant group. Its coordinates
extend to the whole row because every other reading either repeats one
coordinate or is constant.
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

def copies (z : Finset V → ℤ) (u : A) := {j | SameReading probe z u.val j}

def pack (z : Finset V → ℤ) (A : Set V) := Set.range (copies z : A → Set V)

def label (z : Finset V → ℤ) (u : A) : pack z A := ⟨copies z u,⟨u,rfl⟩⟩

section
variable (t : Tight probe z A)
include t

omit [DecidableEq V] in
theorem groups : Packing (pack z A) := by
  constructor
  · rintro _ ⟨u,rfl⟩
    exact ⟨u.val,fun _ _ _ _ => Iff.rfl⟩
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ i a b
  rw [t.different_groups u v a b]

omit [DecidableEq V] in
theorem no_repeat : Function.Injective (copies z : A → Set V) := by
  intro u v e
  have h : u.val ∈ copies z u := fun _ _ _ _ => Iff.rfl
  exact t.different_groups u v h (show u.val ∈ copies z v from e ▸ h)

omit [DecidableEq V] in
theorem how_many : (pack z A).ncard = A.ncard := by
  rw [pack,← Set.image_univ,Set.ncard_image_of_injective _ (no_repeat t),
    Set.ncard_univ,Nat.card_coe_set_eq]

omit [DecidableEq V] in
theorem labels : Function.Injective (label z : A → pack z A) :=
  fun _ _ e => no_repeat t (congrArg Subtype.val e)

theorem whole_row (h : o ∈ occupied z) (b : x ∈ occupied z) :
    vertex o (label z '' pattern probe A o x) = x := by
  let D := label z '' pattern probe A o x
  have r (i : V) : moving D i ↔ ¬probe i o x := by
    constructor
    · rintro ⟨_,⟨u,k,rfl⟩,m⟩ a
      exact k ((show SameReading probe z u.val i from m) o h x b |>.mpr a)
    intro g
    rcases t.all_readings ⟨o,neg_ne_self.mpr h⟩ i with q|⟨u,a,_⟩
    · exact (g (q _ h _ b)).elim
    exact ⟨_,⟨u,fun e => g ((a o h x b).mp e),rfl⟩,a⟩
  apply Finset.ext
  intro i
  have e := changed o D i
  rw [r,not_not] at e
  change ((i ∈ o ↔ i ∈ vertex o D) ↔ (i ∈ o ↔ i ∈ x)) at e
  change i ∈ vertex o D ↔ i ∈ x
  tauto

theorem recover_weights (h : o ∈ occupied z) : painted (pack z A) o (z o) = z := by
  have p := groups t
  have b (x) (a : x ∈ occupied z) : painted (pack z A) o (z o) x = z x := by
    have l := p.value o (z o) (label z '' pattern probe A o x)
    rw [whole_row t h a,Set.ncard_image_of_injective _ (labels t)] at l
    exact l.trans (t.weight h a).symm
  have e : occupied z = occupied (painted (pack z A) o (z o)) :=
    Set.eq_of_subset_of_ncard_le (fun x a g => a ((b x a).symm.trans g))
      (by rw [p.size o h,how_many t,t.2.1])
  funext x
  by_cases a : x ∈ occupied z
  · exact b x a
  have n : x ∉ occupied (painted (pack z A) o (z o)) := by rwa [← e]
  exact (not_not.mp n).trans (not_not.mp a).symm

theorem recover_diagram (h : o ∈ occupied z) : diagram z = pack z A := by
  have v := support (pack z A) o (show z o ≠ 0 from h)
  rw [recover_weights t h] at v
  exact (groups t).recover v

end

#print axioms groups
#print axioms no_repeat
#print axioms how_many
#print axioms labels
#print axioms whole_row
#print axioms recover_weights
#print axioms recover_diagram

end Contrast.Binary

end GaloisForLFunctions.HTGeometry.Distinctions
