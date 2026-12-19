import GaloisForLFunctions.HTGeometry.UniformObservations.AnalyticPolarization
import GaloisForLFunctions.HTGeometry.UniformObservations.JordanExtension

/-!
# Extending subset incidences by a common phase

No degree, conjugation rule or law of composition occurs in the
extension problem. The zero input is silent whenever the two-blocker
test holds. Conversely, in any extension satisfying the fundamental
identity, the empty and full masks already force silence.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Phase

open Quadratic Activation

namespace Response

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {q : V → V → V} (h : Response q)
include h

theorem diagonal (s : ∀ y, q 0 y = 0) : diagonalOf (polarize q) = q := by
  funext x y
  rw [diagonalOf,polarize,← two_smul ℂ x,h.scales s]
  module

theorem polar (s : ∀ y, q 0 y = 0) (y : V) :
    ∃ B : V →L[ℂ] V →L[ℂ] V, ∀ x z,
      polarize q x y z = (2 : ℂ)⁻¹ • (B x z + B z x) := by
  obtain ⟨B,u⟩ := h.decomposes y
  have e (x : V) : q x y = B x x := by simpa only [s,sub_zero] using u x
  refine ⟨B,fun x z => ?_⟩
  simp only [polarize,e,map_add,_root_.add_apply]
  congr 1
  abel

end Response

variable {E : Type*} [Fintype E] {N : Set (Set E)} {q : (E → ℂ) → (E → ℂ) → E → ℂ}

/-- Only yes/no values are supplied. The probe enters additively. -/
def Fits (N : Set (Set E)) (q : (E → ℂ) → (E → ℂ) → E → ℂ) : Prop :=
  Response q ∧ ∀ (S : Set E) (i j : E),
    q (indicator S) (indicator {j}) i = if Gate N S i j then 1 else 0

namespace Fits

variable (f : Fits N q)
include f

theorem triple (s : ∀ y, q 0 y = 0) : FitsTable N (polarize q) := by
  constructor
  · intro x y z
    obtain ⟨B,b⟩ := f.1.polar s y
    rw [b,b,add_comm]
  · intro a b c d
    obtain ⟨B,g⟩ := f.1.polar s c
    simp only [g,map_add,_root_.add_apply,smul_add]
    abel
  · intro a b c d
    simp only [polarize,f.1.probe,smul_add,smul_sub]
    abel
  · intro c x y z
    obtain ⟨B,b⟩ := f.1.polar s y
    simp only [b,map_smul,_root_.smul_apply,← smul_add]
    rw [smul_comm]
  · intro c x y z
    simp only [polarize,f.1.conjugates s,← smul_sub]
    rw [smul_comm]
  intro S i j
  change diagonalOf (polarize q) (indicator S) (indicator {j}) i = _
  rw [f.1.diagonal s,f.2]

theorem mask (S : Set E) (i j : E) :
    q (indicator S) (indicator {j}) i = signal N (indicator S) i j := by
  rw [f.2,signal_mask]
  rfl

theorem at_full (j : E) : q 1 (indicator {j}) = 1 := by
  have one : indicator (Set.univ : Set E) = 1 := by funext i; simp [indicator]
  funext i
  have v := f.mask Set.univ i j
  rwa [one,all_one] at v

theorem at_empty (i j : E) : q 0 (indicator {j}) i =
    if Gate N ∅ i j then 1 else 0 := by
  have z : indicator (∅ : Set E) = 0 := by funext k; simp [indicator]
  simpa only [z] using f.2 ∅ i j

theorem silent (e : ∀ i j, q 0 (indicator {j}) i = 0) (y : E → ℂ) : q 0 y = 0 := by
  rw [← Intrinsic.probe_sum y]
  apply sum_induction (fun i => y i • indicator {i}) (fun v => q 0 v = 0)
  · intro u v hu hv
    rw [f.1.probe,hu,hv,add_zero]
  · exact f.1.probe_zero _
  intro i _
  rw [f.1.at_zero,show q 0 (indicator {i}) = 0 from funext (fun j => e j i),smul_zero]

theorem silent_of_pairs (p : Pairs N) : ∀ y, q 0 y = 0 := by
  apply f.silent
  intro i j
  rw [f.at_empty]
  apply if_neg
  rintro (g|g)
  · exact g.2.1
  obtain ⟨_,_,k⟩ := p.partner g.1
  have b := (p.reciprocal g.1 k).left
  exact g.2 _ b.1 b.2

/-- At the middle input zero every column of the background coincides.
Its diagonal is zero, so the common column must vanish. -/
theorem silent_of_identity (d : Fundamental q) : ∀ y, q 0 y = 0 := by
  have fixed (j : E) : q 0 (indicator {j}) = q 1 (q 0 1) := by
    have v := d 1 0 (indicator {j})
    rwa [f.1.probe_zero,f.at_full] at v
  apply f.silent
  intro i j
  rw [fixed,← fixed i,f.at_empty]
  exact if_neg (by rintro (h|h); exact h.2.1; exact h.1 (.inl rfl))

theorem equality (p : Pairs N) (t : Triples N) : q = Q N := by
  have s := f.silent_of_pairs p
  rw [← f.1.diagonal s,(f.triple s).forced p t]
  exact (system ((fundamental_iff _).mpr (sufficient p t))).2

theorem rigidity (d : Fundamental q) : q = Q N ∧ Pairs N ∧ Triples N := by
  have s := f.silent_of_identity d
  have e := f.1.diagonal s
  have a := f.triple s
  have h := a.full (by rwa [e])
  have k := (activation_iff _).mpr ((fundamental_iff _).mp h)
  exact ⟨f.equality k.1 k.2,k⟩

end Fits

#print axioms Response.diagonal
#print axioms Response.polar
#print axioms Fits.triple
#print axioms Fits.silent_of_pairs
#print axioms Fits.silent_of_identity
#print axioms Fits.equality
#print axioms Fits.rigidity

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Phase
