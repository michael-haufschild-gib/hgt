import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.CorrectedPairs.Simultaneous

/-! # Counting energy pairs whose phase ratio lies in the circuit field -/
open Finset
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.CorrectedPairs
open private count_ties from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.CorrectedPairs.Simultaneous
noncomputable section
variable {K I : Type} [Field K] [Algebra K ℂ]

/-- Changing a reading by a nonzero field element defines an equivalence
relation. Choosing one representative per class realizes all field-valued
pair ratios as literal equalities after a single phase correction. -/
private theorem class_corrections (F : IntermediateField K ℂ) (p : I→ℂ) (hp : ∀ i, p i≠0) :
    ∃ c : I→ℂ, (∀ i, c i≠0) ∧ (∀ i, c i∈F) ∧
      ∀ i j, p i/p j∈F → p i/c i=p j/c j := by
  let S : Setoid I := {
    r := fun i j => p i/p j∈F
    iseqv := ⟨fun i => by rw [div_self (hp i)]; exact F.one_mem, fun {i j} h => by
      simpa only [inv_div] using F.inv_mem h, fun {i j k} h₁ h₂ => by
      have h := F.mul_mem h₁ h₂
      rwa [show p i/p j*(p j/p k)=p i/p k by field_simp [hp j,hp k]] at h⟩ }
  let rep (i : I) := (Quotient.mk S i).out
  have hr (i : I) : p i/p (rep i)∈F :=
    @Quotient.exact I S i (rep i) (Quotient.out_eq _).symm
  let c (i : I) := p i/p (rep i)
  have hq (i) : p i/c i=p (rep i) := by dsimp only [c]; field_simp [hp i,hp (rep i)]
  refine ⟨c,fun i => div_ne_zero (hp i) (hp _),hr,?_⟩
  intro i j hij
  rw [hq,hq]
  exact congrArg (fun x : Quotient S => p x.out) (@Quotient.sound I S i j hij)

variable [Fintype I]

/-- Independent relative energy phases permit at most L(L+1)/2 ordered
positive gaps with field-valued ratios, where L counts lost labels. -/
theorem field_pair_bound (F : IntermediateField K ℂ) {k m L : ℕ}
    (hF : Algebra.trdeg K F≤(m:Cardinal)) (w : I→ℝ) (p : I→ℂ) (hp : ∀ i, p i≠0)
    (b : I) (σ : Fin k→I) (hi : AlgebraicIndependent K (fun j => p (σ j)/p b))
    (hL : Fintype.card I+m≤k+1+L) :
    2*(univ.filter (fun y : I×I => w y.2<w y.1 ∧ p y.1/p y.2∈F)).card≤L*(L+1) := by
  classical
  obtain ⟨c,hc,hm,he⟩ := class_corrections F p hp
  let q (i : I) := p i/c i
  have h := corrected_class_count F hF p c hp hc hm b σ hi
  have hq := count_ties w q (L:=L) (by change Fintype.card I≤L+(univ.image (fun i => p i/c i)).card; omega)
  apply (Nat.mul_le_mul_left 2 (card_le_card ?_)).trans hq
  intro y hy
  obtain ⟨hw,hv⟩ := (mem_filter.mp hy).2
  exact mem_filter.mpr ⟨mem_univ _,hw,he _ _ hv⟩

#print axioms field_pair_bound
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.CorrectedPairs
