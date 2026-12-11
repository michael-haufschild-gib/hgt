import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.Majorana.Rays
import GaloisForLFunctions.HTGeometry.ChainPauliFinFamily

/-! # The diagonal and subdiagonal are physical Pauli terms -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames.Majorana
noncomputable section
variable {K : ℕ}

def site (i : Fin K) (z : Fin 3) : ChainLabel K :=
  ⟨fun s => if s.val = i.val then some z else none, by
    intro s t hs ht
    simp only [ne_eq,ite_eq_right_iff,reduceCtorEq,imp_false,not_not] at hs ht
    omega, by
    intro he
    have h := congrFun he i
    simp [pauliIdentityLabel] at h⟩

/-- Z on a wall, reduced to the endpoint Z when i is zero. -/
def wall (i : Fin K) : ChainLabel K :=
  ⟨fun s => if s.val+1 = i.val ∨ s.val = i.val then some 2 else none, by
    intro s t hs ht
    simp only [ne_eq,ite_eq_right_iff,reduceCtorEq,imp_false,not_not] at hs ht
    omega, by
    intro he
    have h := congrFun he i
    simp [pauliIdentityLabel] at h⟩

theorem same_index (i : Fin K) :
    left i * right i = finitePauliMatrix (wall i).val := by
  have hpha : ∏ s : Fin K, optPhase (ray K i.val 2 s) (ray K (i.val+1) 1 s) = Complex.I := by
    rw [prod_eq_single i]
    · simp [ray,optPhase]
    · intro s _ hne
      rcases hne.lt_or_gt with h|h
      · have h' : s.val+1 < i.val+1 := by omega
        rw [show ray K (i.val+1) 1 s = none by rw [ray,if_pos h'],optPhase_none_right]
      · have h' : i.val+1 < s.val+1 := by omega
        have h'' : i.val < s.val+1 := by omega
        simp only [ray,if_neg (not_lt.mpr h'.le),if_neg h'.ne',if_neg (not_lt.mpr h''.le),
          if_neg h''.ne',optPhase_self]
    · simp
  have hword : (fun s => optMul (ray K i.val 2 s) (ray K (i.val+1) 1 s)) = (wall i).val := by
    funext s
    rcases lt_trichotomy s i with h|rfl|h
    · have h' : s.val+1 < i.val+1 := by omega
      rw [show ray K (i.val+1) 1 s = none by rw [ray,if_pos h'],optMul_none_right]
      simp only [ray,wall]
      split_ifs <;> first | rfl | omega
    · simp only [ray,wall,not_lt.mpr (Nat.le_succ _),Nat.succ_ne_self,
        lt_self_iff_false,if_false,if_true,or_true]
      rfl
    · have h' : i.val+1 < s.val+1 := by omega
      have h'' : i.val < s.val+1 := by omega
      simp [ray,wall,not_lt.mpr h'.le,not_lt.mpr h''.le,h''.ne',optMul_self,show s.val ≠ i.val by omega]
  rw [left,right,mul_smul_comm,finitePauliMatrix_mul,hpha,hword,smul_smul,neg_mul,
    Complex.I_mul_I,neg_neg,one_smul]

theorem next_index {i j : Fin K} (h : i.val = j.val+1) :
    left i * right j = -finitePauliMatrix (site j 0).val := by
  have hpha : ∏ s : Fin K, optPhase (ray K (j.val+1) 2 s) (ray K (j.val+1) 1 s) = -Complex.I := by
    rw [prod_eq_single j]
    · simp only [ray,lt_self_iff_false,if_false,if_true]
      rfl
    · intro s _ hs
      have hn : s.val+1 ≠ j.val+1 := by omega
      unfold ray
      rw [if_neg hn,if_neg hn,optPhase_self]
    · simp
  have hword : (fun s => optMul (ray K (j.val+1) 2 s) (ray K (j.val+1) 1 s)) =
      (site j 0).val := by
    funext s
    by_cases e : s.val = j.val
    · rw [show s=j from Fin.ext e]
      simp only [ray,site,lt_self_iff_false,if_false,if_true]
      rfl
    · have hn : s.val+1 ≠ j.val+1 := by omega
      simp only [ray,site,if_neg e,if_neg hn,optMul_self]
  rw [left,right,h,mul_smul_comm,finitePauliMatrix_mul,hpha,hword,smul_smul,neg_mul_neg,
    Complex.I_mul_I,neg_one_smul]

#print axioms same_index
#print axioms next_index
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames.Majorana
