import GaloisForLFunctions.HTGeometry.UniformObservations.PairReading

/-!
# Optimal fixed-length recovery of the labelled scalar

Every assignment of bits to unordered pairs is realised. The two-site
inputs attain the resulting lower bound even without adaptive choices.
The lower bound concerns the complete scalar on arbitrary tables.
-/

open Finset
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Reading

open Mixture

abbrev Slots (E : Type*) [Fintype E] := ↥((univ : Finset E).powersetCard 2)

theorem slots_count (E : Type*) [Fintype E] :
    Fintype.card (Slots E) = (Fintype.card E).choose 2 := by
  unfold Slots
  rw [Fintype.card_coe,card_powersetCard,card_univ]

variable {E : Type*} [Fintype E] {N M : Set (Set E)}

def pairSlot {x y : E} (d : x ≠ y) : Slots E :=
  ⟨{x,y},mem_powersetCard.mpr ⟨subset_univ _,card_pair d⟩⟩

def code (N : Set (Set E)) (s : Slots E) : Bool := decide ((s.val : Set E) ∈ N)

def realize (u : Slots E → Bool) : Set (Set E) :=
  {S | ∃ s : Slots E, (s.val : Set E) = S ∧ u s = true}

theorem code_realize (u : Slots E → Bool) : code (realize u) = u := by
  funext s
  apply Bool.eq_iff_iff.mpr
  rw [code,decide_eq_true_eq,realize,Set.mem_setOf_eq]
  refine ⟨?_,fun p => ⟨s,rfl,p⟩⟩
  rintro ⟨t,e,h⟩
  exact (show t = s from Subtype.ext (Finset.coe_injective e)) ▸ h

theorem test_exists (s : Slots E) :
    ∃ z : E → ℂ, ∀ N : Set (Set E), z ∈ accepted (returned N) ↔ code N s = true := by
  obtain ⟨x,y,d,e⟩ := card_eq_two.mp (mem_powersetCard.mp s.property).2
  exact ⟨probe x y,fun N => by rw [read_pair N d,code,decide_eq_true_eq,e,coe_pair]⟩

theorem answers_iff : code N = code M ↔ returned N = returned M := by
  constructor
  · intro h
    apply finite_test.mpr
    intro x y d
    have t := Bool.eq_iff_iff.mp (congrFun h (pairSlot d))
    rw [read_pair N d,read_pair M d]
    simpa only [code,decide_eq_true_eq,pairSlot,coe_pair] using t
  intro h
  funext s
  obtain ⟨z,q⟩ := test_exists s
  rw [Bool.eq_iff_iff,← q,← q,h]

/-- The transcript may be any function of the acceptance set. -/
theorem lower {k : ℕ} (F : Set (E → ℂ) → Fin k → Bool)
    (faithful : ∀ N M, F (accepted (returned N)) = F (accepted (returned M)) →
      returned N = returned M) : (Fintype.card E).choose 2 ≤ k := by
  let enc := fun u : Slots E → Bool => F (accepted (returned (realize u)))
  have inj : Function.Injective enc := by
    intro u v h
    have p := answers_iff.mpr (faithful (realize u) (realize v) h)
    rwa [code_realize,code_realize] at p
  have l := Fintype.card_le_of_injective enc inj
  simp only [Fintype.card_fun,Fintype.card_bool,slots_count,Fintype.card_fin] at l
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp l

/-- The same inputs and decoder must work for every exclusion table. -/
def Achievable (E : Type*) [Fintype E] (k : ℕ) : Prop :=
  ∃ (q : Fin k → E → ℂ) (g : (Fin k → Bool) → (E → ℂ) → ℂ), ∀ N,
    g (fun i => decide (q i ∈ accepted (returned N))) = returned N

theorem optimum (E : Type*) [Fintype E] :
    IsLeast {k | Achievable E k} ((Fintype.card E).choose 2) := by
  constructor
  · let e := Fintype.equivFinOfCardEq (slots_count E)
    choose q h using (test_exists (E := E))
    refine ⟨fun i => q (e.symm i),fun b => returned (realize (fun s => b (e s))),fun N => ?_⟩
    apply answers_iff.mp
    rw [code_realize]
    funext s
    change decide (q (e.symm (e s)) ∈ accepted (returned N)) = code N s
    rw [Bool.eq_iff_iff,decide_eq_true_eq,e.symm_apply_apply,h]
  rintro k ⟨q,g,r⟩
  refine lower (fun B i => decide (q i ∈ B)) fun N M h => ?_
  exact (r N).symm.trans ((congrArg g h).trans (r M))

#print axioms code_realize
#print axioms test_exists
#print axioms answers_iff
#print axioms lower
#print axioms optimum

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Reading
