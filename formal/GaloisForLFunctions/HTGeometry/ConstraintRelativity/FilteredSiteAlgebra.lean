import GaloisForLFunctions.HTGeometry.ConstraintRelativity.DelayedActions
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.JetOrder

/-!
# The split algebra of a multiplicative filtration of functions

Let F₀ ⊆ F₁ ⊆ ⋯ be subspaces of functions on ι, containing the
constant functions, with FᵢFⱼ ⊆ Fᵢ₊ⱼ. In the product of copies of
k[t]/tᴺ take exactly the tuples whose jth coefficient belongs to Fⱼ.
This algebra projects onto every factor. Its dimension is the sum
of the first N dimensions.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}

namespace Filtration
open Configuration Configuration.Diagram

variable {F : ℕ → Submodule k (ι → k)} {a : ι → k}

abbrev Branch (k : Type*) [Field k] (N : ℕ) (_i : ι) := Jet k N

def Valid (N : ℕ) (F : ℕ → Submodule k (ι → k)) : Prop :=
  1 ∈ F 0 ∧ Monotone F ∧ (∀ i j, ∀ a ∈ F i, ∀ b ∈ F j, a*b ∈ F (i+j)) ∧
    ∀ j, N ≤ j → F j = ⊤

theorem Valid.one (h : Valid N F) (i : ℕ) : 1 ∈ F i := h.2.1 (Nat.zero_le _) h.1

theorem necessary {M : Type*} [AddCommGroup M] [Module k M]
    {P : ι → Submodule k M} {T : End k M} (hi : Invariant T P) (ht : T^N = 0) :
    Valid N (level T P) := by
  refine ⟨level_one _ _ _,level_mono _ _,fun _ _ _ ha _ hb => level_mul hi ha hb,?_⟩
  intro j hj
  exact top_unique ((level_top ht P).ge.trans (level_mono T P hj))

def coeff (i : ℕ) (v : ι → Jet k N) (x : ι) := row k N i (v x)

theorem product (hi : i < N) (u v : ι → Jet k N) :
    coeff i (u*v) = ∑ p ∈ Finset.antidiagonal i, coeff p.1 u * coeff p.2 v := by
  funext x
  rw [Finset.sum_apply]
  exact row_mul k hi (u x) (v x)

def mono (N i : ℕ) (a : ι → k) (x : ι) := mon N i (a x)

theorem coeff_mono (hi : i < N) (j : ℕ) (a : ι → k) :
    coeff i (mono N j a) = if i = j then a else 0 := by
  funext x
  unfold coeff mono
  rw [row_mon k hi]
  split <;> rfl

theorem constant (h : Valid N F) (y : Jet k N) (i : ℕ) :
    coeff i (fun _ : ι => y) ∈ F i := by
  have he : coeff i (fun _ : ι => y) = (row k N i y) • (1 : ι → k) := by
    funext x
    exact (mul_one _).symm
  rw [he]
  exact (F _).smul_mem _ (h.one _)

def splitLaw (h : Valid N F) : Subalgebra k (ι → Jet k N) where
  carrier := {v | ∀ i < N, coeff i v ∈ F i}
  zero_mem' _ _ := constant h 0 _
  one_mem' _ _ := constant h 1 _
  algebraMap_mem' c _ _ := constant h (algebraMap k (Jet k N) c) _
  add_mem' := by
    intro a b ha hb i hi
    have he : coeff i (a+b) = coeff i a + coeff i b :=
      funext fun x => map_add _ (a x) (b x)
    rw [he]
    exact (F i).add_mem (ha i hi) (hb i hi)
  mul_mem' := by
    intro a b ha hb i hi
    rw [product hi]
    apply Submodule.sum_mem
    intro e he
    have hij := Finset.mem_antidiagonal.mp he
    rw [← hij]
    exact h.2.2.1 _ _ _ (ha _ (by omega)) _ (hb _ (by omega))

theorem mono_iff (h : Valid N F) (j : ℕ) (a : ι → k) :
    mono N j a ∈ splitLaw h ↔ a ∈ F j := by
  constructor
  · intro ha
    by_cases hj : j < N
    · have he := ha _ hj
      rwa [coeff_mono hj,if_pos rfl] at he
    · rw [h.2.2.2 j (by omega)]
      exact Submodule.mem_top
  · intro ha i hi
    rw [coeff_mono hi]
    split
    · subst i;exact ha
    · exact (F i).zero_mem

theorem full (h : Valid N F) :
    Full (Diagram.coordinates k (Branch k N)) (splitLaw h) :=
  fun _ y => ⟨⟨fun _ => y,fun i _ => constant h y i⟩,rfl⟩

def control (h : Valid N F) : splitLaw h :=
  ⟨fun _ => truncatedRoot k N,fun i _ => constant h _ i⟩

def components (h : Valid N F) : splitLaw h →ₗ[k] ((j : Fin N) → F j.val) where
  toFun a j := ⟨coeff j.val a.val,a.property _ j.isLt⟩
  map_add' a b := funext fun _ => Subtype.ext (funext fun x => map_add _ (a.val x) (b.val x))
  map_smul' c a := funext fun _ => Subtype.ext (funext fun x => map_smul _ c (a.val x))

theorem bijective (h : Valid N F) : Function.Bijective (components h) := by
  constructor
  · intro a b he
    apply Subtype.ext
    funext x
    apply equal k
    intro j hj
    exact congrFun (congrArg Subtype.val (congrFun he ⟨j,hj⟩)) x
  · intro b
    let v (x : ι) (j : ℕ) := if hj : j < N then (b ⟨j,hj⟩).val x else 0
    let a (x : ι) := assemble N (v x)
    have he (j : ℕ) (hj : j < N) : coeff j a = (b ⟨j,hj⟩).val := by
      funext x
      change row k N j (assemble N (v x)) = _
      rw [row_assemble k hj]
      exact dif_pos hj
    have ha : a ∈ splitLaw h := by
      intro j hj
      rw [he j hj]
      exact (b ⟨j,hj⟩).property
    exact ⟨⟨a,ha⟩,funext fun j => Subtype.ext (he _ j.isLt)⟩

theorem dimension [Fintype ι] (h : Valid N F) :
    finrank k (splitLaw h) = ∑ j ∈ Finset.range N, finrank k (F j) := by
  rw [(LinearEquiv.ofBijective _ (bijective h)).finrank_eq,finrank_pi_fintype]
  exact Fin.sum_univ_eq_sum_range (fun i => finrank k (F i)) N

end Filtration

end
end HTGeometry.ConstraintRelativity.Detector.Jets
