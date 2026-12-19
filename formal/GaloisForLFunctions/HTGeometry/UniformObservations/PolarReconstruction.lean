import GaloisForLFunctions.HTGeometry.UniformObservations.FiveProbes
import GaloisForLFunctions.HTGeometry.UniformObservations.FiveContacts
import GaloisForLFunctions.HTGeometry.UniformObservations.ReturnTrace
import GaloisForLFunctions.HTGeometry.UniformObservations.ProjectiveAction

/-!
# Composition is equivalent to positivity on pairs of inputs

For the scalar built from an arbitrary finite exclusion table, form
the kernel of four relative phases. Positivity on every two samples
implies positivity on all finite samples. Both are equivalent to the
existence of an ordered response. Its two endpoint matrices supply
the Gram vectors. Conversely real readings with no coherent order
exhibit a two by two matrix with diagonal 4, 6 and off-diagonal 5.
-/

open Finset Complex Matrix
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Polar

open GaloisForLFunctions.HTGeometry
open Activation

section Grams

variable {V X Y : Type*}

/-- Finite sums of the scalar Gram kernels from the kernel calculus. -/
theorem finite_gram (e : X → V → ℂ) (s : Finset X) :
    IsPSDKernel (fun z w => ∑ i ∈ s, e i z * conj (e i w)) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [sum_empty,zero_mul] using isPSDKernel_rankOne (fun _ : V => 0)
  | @insert i s n ih =>
    simp only [sum_insert n]
    exact (isPSDKernel_rankOne (e i)).add ih

variable [Fintype X] [Fintype Y]

theorem trace_gram (A B : Matrix X Y ℂ) :
    ((A*Aᴴ)*(B*Bᴴ)).trace =
      ∑ t : X × X, (A*Aᴴ) t.1 t.2 * conj ((B*Bᴴ) t.1 t.2) := by
  have symm (i j : X) : conj ((B*Bᴴ) i j) = (B*Bᴴ) j i := by
    rw [← Complex.star_def,← conjTranspose_apply,conjTranspose_mul,conjTranspose_conjTranspose]
  rw [Fintype.sum_prod_type,trace]
  simp only [diag_apply,symm]
  exact sum_congr rfl fun _ _ => Matrix.mul_apply

theorem left_gram :
    IsPSDKernel (fun A B : Matrix X Y ℂ => ((A*Aᴴ)*(B*Bᴴ)).trace) := by
  simp only [trace_gram]
  exact finite_gram (fun (t : X × X) (A : Matrix X Y ℂ) => (A*Aᴴ) t.1 t.2) univ

theorem endpoint_gram : IsPSDKernel (endpoints (X := X) (Y := Y)) := by
  have g := (left_gram (X := Y) (Y := X)).comp (fun A : Matrix X Y ℂ => Aᴴ)
  simp only [conjTranspose_conjTranspose] at g
  exact (left_gram (X := X) (Y := Y)).add g

end Grams

/-- Every two-sample matrix is a Gram matrix, including a repeated sample. -/
def Two {V : Type*} (K : V → V → ℂ) : Prop :=
  ∀ w : Fin 2 → V, IsPSDKernel (fun i j => K (w i) (w j))

theorem Two.energy {V : Type*} {K : V → V → ℂ} (h : Two K) (z w : V) :
    0 ≤ (25 * K z z + 16 * K w w - 20 * (K z w + K w z)).re := by
  have p := h ![z,w]
  have u := (isPSDKernel_iff_forall_energy_nonneg p.conj_symm).mp p 2 ![-5,4] id
  have eq : kernelEnergy (fun i j => K (![z,w] i) (![z,w] j)) ![-5,4] id =
      25 * K z z + 16 * K w w - 20 * (K z w + K w z) := by
    simp only [kernelEnergy,Fin.sum_univ_two,id_eq,cons_val_zero,cons_val_one,map_neg,conj_ofNat]
    ring
  rwa [eq] at u

variable {E : Type*} [Fintype E] {N : Set (Set E)} {m : E → E → E}

theorem as_endpoints (h : Binary.Responds N m) (z w : E → ℂ) :
    kernel (returned N) z w = endpoints (h.matrix z) (h.matrix w) := by
  rw [normalized h.pairs,average]
  simp only [as_trace h]
  exact four_phase (h.matrix z) (h.matrix w)

theorem positive (h : Binary.Responds N m) : IsPSDKernel (kernel (returned N)) := by
  rw [show kernel (returned N) = fun z w => endpoints (h.matrix z) (h.matrix w)
    from funext fun z => funext fun w => as_endpoints h z w]
  exact endpoint_gram.comp h.matrix

theorem failed_minor (p : Pairs N) (bad : ¬ ∃ m, Binary.Responds N m) :
    ∃ S T : Finset E, S.card = 2 ∧ T.card = 3 ∧ Disjoint S T ∧
      kernel (returned N) (mask S) (mask S) = 4 ∧
      kernel (returned N) (mask T) (mask T) = 6 ∧
      kernel (returned N) (mask S) (mask T) = 5 ∧
      kernel (returned N) (mask T) (mask S) = 5 := by
  obtain ⟨S,T,a,b,d,u,v,k,l⟩ := grouped_readings p bad
  refine ⟨S,T,a,b,d,?_,?_,?_,?_⟩
  · rw [diagonal (at_zero N),u]
    norm_num
  · rw [diagonal (at_zero N),v]
    norm_num
  · rw [normalized p,average,mixed_part p,k]
  · rw [normalized p,average,mixed_part p,l]

theorem from_two (h : Two (kernel (returned N))) : ∃ m, Binary.Responds N m := by
  have p := (Reality.reality_iff N).mp (real_of_diagonal
    (fun z => (h (fun _ => z)).conj_symm 0 0))
  by_contra bad
  obtain ⟨S,T,_,_,_,u,v,k,l⟩ := failed_minor p bad
  have e := h.energy (mask S) (mask T)
  rw [u,v,k,l] at e
  norm_num at e

theorem two_iff (N : Set (Set E)) :
    Two (kernel (returned N)) ↔ ∃ m, Binary.Responds N m :=
  ⟨from_two,fun ⟨_,h⟩ w => (positive h).comp w⟩

theorem positive_iff (N : Set (Set E)) :
    IsPSDKernel (kernel (returned N)) ↔ ∃ m, Binary.Responds N m :=
  ⟨fun h => from_five (five_of_positive h),fun ⟨_,h⟩ => positive h⟩

theorem two_all (N : Set (Set E)) :
    Two (kernel (returned N)) ↔ IsPSDKernel (kernel (returned N)) :=
  (two_iff N).trans (positive_iff N).symm

/-- All tests on the left concern scalar evaluations on superpositions.
The right-hand side includes the possibility of reversing the two labels. -/
theorem reconstruction (N : Set (Set E)) :
    Two (kernel (returned N)) ↔
      ∃ (m : E → E → E) (h : Binary.Responds N m),
        (∀ g, Binary.Responds N g → g = m ∨ g = Binary.reverse m) ∧
        (∀ x y z, m (m x y) z = m x z ∧ m x (m y z) = m x z) ∧
        (∀ z w, kernel (returned N) z w = endpoints (h.matrix z) (h.matrix w)) ∧
        (∀ z, Peak N z ↔ ∃ a b, h.matrix z = criticalHorizonSegreTensor a b) ∧
        ∃! n, Binary.Responds (Projective.family N) n ∧
          ∀ x y, n (Projective.embed h.pairs x) (Projective.embed h.pairs y) =
            Projective.embed h.pairs (m x y) := by
  rw [two_iff]
  constructor
  · rintro ⟨m,h⟩
    exact ⟨m,h,fun _ => h.classification,h.collapse,as_endpoints h,h.peak_iff,
      Projective.lift_unique h.pairs h⟩
  · rintro ⟨m,h,_⟩
    exact ⟨m,h⟩

#print axioms endpoint_gram
#print axioms as_endpoints
#print axioms failed_minor
#print axioms two_iff
#print axioms positive_iff
#print axioms two_all
#print axioms reconstruction

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Polar
