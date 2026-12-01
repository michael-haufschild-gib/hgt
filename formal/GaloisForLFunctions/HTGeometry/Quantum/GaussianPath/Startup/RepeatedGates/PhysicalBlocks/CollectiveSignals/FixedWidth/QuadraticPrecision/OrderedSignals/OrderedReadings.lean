import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.SandwichMean

/-! # Factorization of a joint reading when the missing transfers are ordered -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (I : Type*) := Matrix I I ℂ
private abbrev Test (I : Type*) [Fintype I] [DecidableEq I] := unitary (Mat I) × unitary (Mat I)

def conjugated (V : unitary (Mat I)) (a : Test I) : Test I := (V⁻¹*a.1*V,a.2)

private theorem pullback (V : unitary (Mat I)) (p : ℝ) (L : List (Test I)) :
    star V.val*sandwichMean p L V.val=sandwichMean p (L.map (conjugated V)) 1 := by
  induction L with
  | nil => exact (Unitary.mem_iff.mp V.2).1
  | cons a L ih =>
    simp only [List.map_cons,sandwichMean,mul_add,Matrix.mul_smul,←ih]
    congr 2
    change star V.val*(a.1.val*sandwichMean p L V.val*a.2.val)=
      (star V.val*a.1.val*V.val)*(star V.val*sandwichMean p L V.val)*a.2.val
    simp only [mul_assoc,←mul_assoc V.val (star V.val),(Unitary.mem_iff.mp V.2).2,one_mul]

/-- The averaged single reading of a pair. -/
def singleReading (p : ℝ) (a : Test I) : Mat I := ((1-p:ℝ):ℂ) • 1+(p:ℂ) • (a.1.val*a.2.val)

private theorem move_flip (p : ℝ) (a : Test I) (L : List (Test I))
    (h : ∀ b∈L, Commute a.2.val b.1.val ∧ Commute a.2.val b.2.val) :
    Commute a.2.val ((L.map (singleReading p)).prod) := by
  apply Commute.list_prod_right
  intro Y hY
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hY
  obtain ⟨hf,hq⟩ := h b hb
  exact ((Commute.one_right _).smul_right _).add_right ((hf.mul_right hq).smul_right _)

private theorem ordered_product (p : ℝ) (L : List (Test I))
    (h : L.Pairwise fun a b => Commute a.2.val b.1.val ∧ Commute a.2.val b.2.val) :
    sandwichMean p L 1=(L.map (singleReading p)).prod := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp h
    rw [sandwichMean,ih htail,List.map_cons,List.prod_cons,singleReading,add_mul,Matrix.smul_mul,
      Matrix.smul_mul,one_mul,mul_assoc a.1.val,mul_assoc a.1.val,(move_flip p a L hhead).eq]

/-- If each input flip commutes with all subsequent output probes
and input flips, the physical single-use mean is an ordered product. -/
theorem ordered_reading (V : unitary (Mat I)) (p : ℝ) (L : List (Test I))
    (h : (L.map (conjugated V)).Pairwise fun a b => Commute a.2.val b.1.val ∧ Commute a.2.val b.2.val) :
    star V.val*sandwichMean p L V.val=
      ((L.map (conjugated V)).map (singleReading p)).prod :=
  (pullback V p L).trans (ordered_product p _ h)

#print axioms ordered_reading
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
