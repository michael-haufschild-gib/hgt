import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.UniformDeletions.FilteredMoments

/-! # A polynomial mask detects precisely the affine relations on surviving levels -/

open Matrix Polynomial Finset
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.UniformDeletions
noncomputable section
variable {F I S : Type*} [Field F] [Fintype I] [Fintype S]

/-- Scalar, clock and onsite response coefficients after the specified deletions. -/
def affineRigidity (E : S→F) (Q : S→I→F) (T : Finset S) : Prop :=
  ∀ (b d : F) (u : I→F), (∀ s∉T, b+d*E s+(∑ j, Q s j*u j)=0) →
    d=0 ∧ (∀ j, u j=0) ∧ b=0

/-- The monic polynomial with the designated energies as roots. -/
def mask {R : Type*} [CommRing R] (e : S→R) (T : Finset S) : R[X] := ∏ i∈T, (X-C (e i))

private theorem mask_degree (E : S→F) (T : Finset S) : (mask E T).natDegree<T.card+1 := by
  apply Nat.lt_succ_of_le
  exact (Polynomial.natDegree_prod_le T _).trans (by simp)

private theorem sum_mask (E : S→F) (Q : S→I→F) (W : S→F) (v : Row I 0→F) (s : S) :
    (∑ r, v r • (Matrix.of fun r s => responseRows 0 E Q r s*W s) r) s =
      (v (.inl 0)+v (.inl 1)*E s+∑ j, Q s j*v (.inr (j,0)))*W s := by
  simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.of_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fin.sum_univ_two,Fin.sum_univ_one,responseRows,Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one,one_mul,
    add_mul,sum_mul]
  congr 1
  · ring
  · exact sum_congr rfl fun j _ => by ring

private theorem mask_independence (E : S→F) (Q : S→I→F) (T : Finset S)
    (W : S→F) (hW : ∀ s, W s=0 ↔ s∈T) :
    LinearIndependent F (Matrix.of fun r s => responseRows 0 E Q r s*W s) ↔ affineRigidity E Q T := by
  classical
  constructor
  · intro h b d u hz
    let v : Row I 0→F := Sum.elim (Fin.cases b (fun _ => d)) (fun p => u p.1)
    have h₀ : v (.inl 0)=b := rfl
    have h₁ : v (.inl 1)=d := rfl
    have h₂ (j : I) : v (.inr (j,0))=u j := rfl
    have he : ∑ r, v r • (Matrix.of fun r s => responseRows 0 E Q r s*W s) r=0 := by
      funext s
      rw [sum_mask,h₀,h₁]
      simp only [h₂,Pi.zero_apply]
      by_cases hs : s∈T
      · exact mul_eq_zero_of_right _ ((hW s).mpr hs)
      · exact mul_eq_zero_of_left (hz s hs) _
    have hv := Fintype.linearIndependent_iff.mp h v he
    exact ⟨hv (.inl 1),fun j => hv (.inr (j,0)),hv (.inl 0)⟩
  · intro h
    apply Fintype.linearIndependent_iff.mpr
    intro v hz
    have hl (s : S) (hs : s∉T) :
        v (.inl 0)+v (.inl 1)*E s+∑ j, Q s j*v (.inr (j,0))=0 := by
      have he := congrFun hz s
      rw [sum_mask,Pi.zero_apply] at he
      exact (mul_eq_zero.mp he).resolve_right fun hw => hs ((hW s).mp hw)
    obtain ⟨h₁,h₂,h₀⟩ := h _ _ _ hl
    rintro (k|⟨j,k⟩)
    · fin_cases k <;> assumption
    · exact (Subsingleton.elim k 0) ▸ h₂ j

/-- Independence of the filtered trace rows is equivalent to affine
rigidity on the complement of the deleted levels in the true energy frame. -/
theorem erased_moments_iff {D : ℕ} (M : Matrix (Fin D) (Fin D) ℂ) (A : I→Matrix (Fin D) (Fin D) ℂ)
    (U : unitaryGroup (Fin D) ℂ) (E : Fin D→ℂ) (hE : Function.Injective E)
    (he : M=U.val*diagonal E*U.valᴴ) (T : Finset (Fin D)) (σ : Equiv.Perm (Fin D)) :
    LinearIndependent ℂ (filterRows (fun k : Fin (T.card+1) => (mask (E ∘ σ) T).coeff k.val)
      (momentRows (g:=T.card) M A)) ↔ affineRigidity E (fun s i => (U.valᴴ*A i*U.val) s s) (T.map σ.toEmbedding) := by
  rw [filtered_physical _ M A U E he,independent_power _ E hE,vecPoly_coeff (mask_degree _ _)]
  apply mask_independence
  intro s
  simp only [mask,eval_prod,eval_sub,eval_X,eval_C,prod_eq_zero_iff,sub_eq_zero,Function.comp_apply,
    hE.eq_iff,Finset.mem_map,Function.Embedding.coeFn_mk,Equiv.coe_toEmbedding]
  exact exists_congr fun i => and_congr_right fun _ => eq_comm

#print axioms erased_moments_iff
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.UniformDeletions
