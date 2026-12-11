import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.Majorana.Bonds
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.Majorana.Joint

/-! # A whole prefix of paired generators is one physical onsite field -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames.Majorana
noncomputable section
variable {K r : ℕ}

private theorem paired_last {R : Type*} [Ring R] (p q : Fin (r+1) → R)
    (h : ∀ i : Fin r, Commute (q i.castSucc) (p (Fin.last r) * q (Fin.last r))) :
    paired p q = paired (p ∘ Fin.castSucc) (q ∘ Fin.castSucc) * (p (Fin.last r) * q (Fin.last r)) := by
  induction r with
  | zero => simp [paired]
  | succ r ih =>
    have ht : ∀ i : Fin r, Commute ((q ∘ Fin.succ) i.castSucc)
        ((p ∘ Fin.succ) (Fin.last r) * (q ∘ Fin.succ) (Fin.last r)) := by
      intro i
      simpa only [Function.comp_apply,Fin.succ_last,Fin.succ_castSucc] using h i.succ
    have h0 := h 0
    rw [Fin.castSucc_zero] at h0
    rw [paired,ih _ _ ht]
    conv_rhs => lhs; rw [paired]
    simp only [Function.comp_apply,Fin.succ_last,Fin.castSucc_zero]
    rw [mul_assoc, mul_assoc (paired _ _),←h0.eq]
    simp only [mul_assoc]
    rfl

private theorem site_step {i j : Fin K} (h : i.val+1 = j.val) :
    finitePauliMatrix (site i 2).val * finitePauliMatrix (wall j).val =
      finitePauliMatrix (site j 2).val := by
  have he (s : Fin K) : optPhase ((site i 2).val s) ((wall j).val s) = 1 := by
    simp only [site,wall]
    split_ifs <;> rfl
  have hm : (fun s => optMul ((site i 2).val s) ((wall j).val s)) = (site j 2).val := by
    funext s
    simp only [site,wall]
    split_ifs <;> first | rfl | omega
  rw [finitePauliMatrix_mul,hm]
  simp only [he,prod_const_one,one_smul]

/-- Telescoping the successive wall signs leaves just the spin at r. -/
theorem paired_prefix (h : r+1 ≤ K) :
    paired (left ∘ Fin.castLE h) (right ∘ Fin.castLE h) =
      finitePauliMatrix (site (⟨r,h⟩ : Fin K) 2).val := by
  induction r with
  | zero =>
    rw [paired,paired,mul_one,Function.comp_apply,Function.comp_apply,same_index]
    apply congrArg finitePauliMatrix
    funext s
    simp [wall,site]
  | succ r ih =>
    have hc (i : Fin (r+1)) :
        Commute (right (Fin.castLE h i.castSucc))
          (left (Fin.castLE h (Fin.last (r+1))) * right (Fin.castLE h (Fin.last (r+1)))) :=
      commute_pair ((left_right K).symm.anti _ _)
        ((right_family K).anti ((Fin.castLE_injective h).ne (Fin.castSucc_ne_last i)))
    rw [paired_last _ _ hc]
    have h' := (Nat.le_succ (r+1)).trans h
    change paired (left ∘ Fin.castLE h') (right ∘ Fin.castLE h') *
      (left (⟨r+1,h⟩ : Fin K) * right (⟨r+1,h⟩ : Fin K)) = _
    rw [ih h',same_index]
    exact site_step rfl

#print axioms paired_prefix
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames.Majorana
