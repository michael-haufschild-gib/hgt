import GaloisForLFunctions.HTGeometry.Distinctions.Physics.ScalarInverse
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.ModelMembership

/-!
# Sharp interaction support under scalar equivalence

The balance equation forces the sign function into the original model.
The detuning equation forces its product with the second energy into
the same model. Thus only unions of two original interactions can occur.
Independent coefficients realize every such union by a single reflection.
-/

open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset Scalar

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Equality of every completed survival moment for every strictly
positive population of the labelled states. -/
def ScalarEqual (E F : X → ℝ) := ∀ m, ∀ w, Preparation w → SameLimit E F w m

theorem ScalarEqual.symm {E F : X → ℝ} (h : ScalarEqual E F) : ScalarEqual F E := by
  intro m w p
  exact (same_limit_iff _).mpr ((same_limit_iff _).mp (h m w p)).symm

def signs (σ : X → Bool) (x : X) : ℝ := if σ x then -1 else 1

omit [DecidableEq X] in
theorem signed_detuning (σ : X → Bool) (z : X → ℤ) (E : X → ℝ) :
    finiteTorusCharacterDetuning (signed σ z) E =
      finiteTorusCharacterDetuning z (signs σ * E) := by
  apply sum_congr rfl
  intro x _
  cases e : σ x <;> simp [signed,signs,e]

omit [DecidableEq X] in
private theorem signed_charge (σ : X → Bool) (z : X → ℤ) :
    finiteTorusCharacterDetuning z (signs σ) = (↑(∑ x, signed σ z x) : ℝ) := by
  rw [Int.cast_sum]
  apply sum_congr rfl
  intro x _
  cases e : σ x <;> simp [signed,signs,e]

variable {V : Type*} [DecidableEq V] {K L : Finset (Finset V)}

/-- All pairwise unions, allowing repetition. -/
def unions (K : Finset (Finset V)) := (K ×ˢ K).image fun p => p.1 ∪ p.2

theorem mem_unions {s : Finset V} :
    s ∈ unions K ↔ ∃ t ∈ K, ∃ u ∈ K, t ∪ u = s := by
  constructor
  · rintro h
    obtain ⟨⟨t,u⟩,q,r⟩ := mem_image.mp h
    exact ⟨t,(mem_product.mp q).1,u,(mem_product.mp q).2,r⟩
  rintro ⟨t,a,u,b,rfl⟩
  exact mem_image.mpr ⟨(t,u),mem_product.mpr ⟨a,b⟩,rfl⟩

private def retain (t : Finset V) (z : Finset V → ℤ) (x : Finset V) :=
  if t ⊆ x then z x else 0

variable [Fintype V] {E F : Finset V → ℝ} {c : Finset V → ℝ}

private theorem retain_tally (t u : Finset V) (z : Finset V → ℤ) :
    tally id (retain t z) u = tally id z (t ∪ u) := by
  apply sum_congr rfl
  intro x _
  by_cases a : t ⊆ x <;> by_cases b : u ⊆ x <;>
    simp [retain,union_subset_iff,a,b]

private theorem detuning_product (z : Finset V → ℤ) (K : Finset (Finset V))
    (c F : Finset V → ℝ) :
    finiteTorusCharacterDetuning z (energy K c * F) =
      ∑ t ∈ K, c t * finiteTorusCharacterDetuning (retain t z) F := by
  simp only [finiteTorusCharacterDetuning,Pi.mul_apply,energy,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro x _
  by_cases a : t ⊆ x
  · simp only [retain,if_pos a]
    ac_rfl
  simp [retain,a]

theorem Fits.mul (e : Fits K E) (f : Fits K F) : Fits (unions K) (E * F) := by
  obtain ⟨d,rfl⟩ := e
  apply (fits_iff _ _).mpr
  intro s n
  rw [detuning_product]
  apply sum_eq_zero
  intro t a
  have q : Silent K (retain t (contrast s)) := by
    intro u b
    rw [retain_tally,tally_contrast,if_neg]
    exact fun r => n (mem_unions.mpr ⟨t,a,u,b,r⟩)
  rw [silent_detuning q f,mul_zero]

/-- The same reflection carries the balance and the detuning equations.
Their two coefficient functions must each belong to the initial model. -/
theorem scalar_factors (hK : ∅ ∈ K) (e : Fits K E) (eq : ScalarEqual E F) :
    ∃ σ, Fits K (signs σ) ∧ Fits K (signs σ * F) := by
  obtain ⟨σ,h⟩ := all_moments_iff.mp eq
  have test (s : Finset V) (n : s ∉ K) :
      signed σ (contrast s) ∈ projectiveSpectralRelationLattice F := by
    apply (h _).mp
    have silent : Silent K (contrast s) := by
      intro t ht
      rw [tally_contrast,if_neg (fun u : t = s => n (u ▸ ht))]
    refine ⟨?_,silent_detuning silent e⟩
    rw [SpectralCharacterBalanced,← tally_empty id]
    exact silent _ hK
  refine ⟨σ,(fits_iff _ _).mpr ?_,(fits_iff _ _).mpr ?_⟩
  · intro s n
    rw [signed_charge,(test s n).1,Int.cast_zero]
  intro s n
  rw [← signed_detuning]
  exact (test s n).2

/-- **Universal upper bound.** No genericity of either spectrum is needed. -/
theorem scalar_bound (hK : ∅ ∈ K) (e : Fits K E) (eq : ScalarEqual E F) :
    Fits (unions K) F := by
  obtain ⟨σ,r,p⟩ := scalar_factors hK e eq
  have invol : signs σ * (signs σ * F) = F := by
    funext x
    cases t : σ x <;> simp [signs,t]
  exact invol ▸ r.mul p

/-- Reflect on precisely the rows containing the chosen interaction. -/
def faceMask (t : Finset V) (x : Finset V) : Bool := decide (t ⊆ x)

theorem reflected_tally (t u : Finset V) (z : Finset V → ℤ) :
    tally id (signed (faceMask t) z) u = tally id z u - 2 * tally id z (t ∪ u) := by
  unfold tally
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases a : t ⊆ x <;> by_cases b : u ⊆ x <;>
    simp [signed,faceMask,union_subset_iff,a,b]
  omega

/-- In the independent model the chosen joint count vanishes on all
relations. The reflected history is consequently balanced as well. -/
theorem scalar_reflection (hK : ∅ ∈ K) (hc : LinearIndependent ℚ c)
    {t : Finset V} (ht : t ∈ K) :
    ScalarEqual (energy K c) (signs (faceMask t) * energy K c) := by
  apply all_moments_iff.mpr
  refine ⟨faceMask t,fun z => ?_⟩
  have e : finiteTorusCharacterDetuning (signed (faceMask t) z)
      (signs (faceMask t) * energy K c) = finiteTorusCharacterDetuning z (energy K c) := by
    rw [← signed_detuning,signed_signed]
  constructor
  · intro h
    refine ⟨?_,e.trans h.2⟩
    have a := (resonance_iff id z K hc).mp h.2
    rw [SpectralCharacterBalanced,← tally_empty id,reflected_tally,union_empty,a _ hK,a _ ht]
    simp
  intro h
  have d := e.symm.trans h.2
  refine ⟨?_,d⟩
  rw [SpectralCharacterBalanced,← tally_empty id]
  exact (resonance_iff id z K hc).mp d _ hK

/-- Each union has a nonzero alternating coefficient in a reflected
competitor. Independence precludes cancellation by other terms. -/
theorem reflection_witness (hc : LinearIndependent ℚ c) {u : Finset V} (hu : u ∈ K)
    (t : Finset V) :
    finiteTorusCharacterDetuning (contrast (t ∪ u)) (signs (faceMask t) * energy K c) ≠ 0 := by
  rw [← signed_detuning]
  intro d
  have a := (resonance_iff id _ K hc).mp d _ hu
  rw [reflected_tally,tally_contrast,tally_contrast,if_pos rfl] at a
  have b : (-1 : ℤ) ^ (t ∪ u).card ≠ 0 := pow_ne_zero _ (by decide)
  split at a <;> omega

/-- **Smallest containing family.** A single original Hamiltonian
has competitors which force every face of the upper bound. -/
theorem scalar_envelope (hK : ∅ ∈ K) (hc : LinearIndependent ℚ c) :
    (∀ F, ScalarEqual (energy K c) F → Fits L F) ↔ unions K ⊆ L := by
  constructor
  · intro all s hs
    obtain ⟨t,a,u,b,rfl⟩ := mem_unions.mp hs
    exact by_contra fun n => reflection_witness hc b t
      ((fits_iff L _).mp (all _ (scalar_reflection hK hc a)) _ n)
  intro sub F eq
  have f := scalar_bound hK (show Fits K (energy K c) from ⟨c,rfl⟩) eq
  exact (fits_iff _ _).mpr fun s n => (fits_iff _ _).mp f s (fun a => n (sub a))

#print axioms scalar_factors
#print axioms scalar_bound
#print axioms scalar_reflection
#print axioms reflection_witness
#print axioms scalar_envelope

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
