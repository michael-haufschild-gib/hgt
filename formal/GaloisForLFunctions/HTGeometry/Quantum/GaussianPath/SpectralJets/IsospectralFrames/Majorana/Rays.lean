import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.Majorana.Clifford
import GaloisForLFunctions.HTGeometry.PauliProductLaw

/-! # Clifford generators on the open spin chain -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames.Majorana
noncomputable section
variable {K : ℕ}

abbrev Word (K : ℕ) := Fin K → Option (Fin 3)
abbrev SpinOp (K : ℕ) := Op (Fin K → Bool)

/-- X on the suffix, with a specified endpoint just before it.
The endpoint at zero lies outside the chain. -/
def ray (K a : ℕ) (z : Fin 3) : Word K := fun i =>
  if i.val+1 < a then none else if i.val+1 = a then some z else some 0

def left (i : Fin K) : SpinOp K := finitePauliMatrix (ray K i.val 2)

def right (i : Fin K) : SpinOp K :=
  (-Complex.I) • finitePauliMatrix (ray K (i.val+1) 1)

private theorem opposite {P Q : Word K} (i : Fin K)
    (h : boolPauliConjugationSign (P i) (Q i) = -1)
    (ho : ∀ j, j ≠ i → boolPauliConjugationSign (P j) (Q j) = 1) :
    finitePauliMatrix P * finitePauliMatrix Q = -(finitePauliMatrix Q * finitePauliMatrix P) := by
  have hs : finitePauliConjugationSign P Q = -1 := by
    rw [finitePauliConjugationSign,prod_eq_single i,h]
    · exact fun j _ hj => ho j hj
    · simp
  have he := congrArg (fun M => M * finitePauliMatrix P) (finitePauliMatrix_conj P Q)
  simp only [hs,mul_assoc,finitePauliMatrix_mul_self,mul_one,neg_one_smul,neg_mul] at he
  exact he

/-- Two different endpoints give exactly one local sign change, at the
later endpoint. Different axes there also allow coincident endpoints. -/
private theorem ray_anti (K : ℕ) {a b : ℕ} {u v : Fin 3} (hab : a ≤ b)
    (hb : 0 < b) (hbK : b ≤ K) (hv : v ≠ 0) (hz : a = b → u ≠ v) :
    finitePauliMatrix (ray K a u) * finitePauliMatrix (ray K b v) =
      -(finitePauliMatrix (ray K b v) * finitePauliMatrix (ray K a u)) := by
  let i : Fin K := ⟨b-1,by omega⟩
  have he : i.val+1 = b := Nat.sub_add_cancel hb
  apply opposite i
  · rcases hab.eq_or_lt with h|h
    · subst a
      simp [ray,he,boolPauliConjugationSign,hz rfl]
    · simp [ray,he,boolPauliConjugationSign,not_lt.mpr h.le,h.ne',Ne.symm hv]
  · intro j hj
    have hn : j.val+1 ≠ b := by
      intro he'
      exact hj (Fin.ext (by omega))
    rcases hn.lt_or_gt with h|h
    · simp [ray,h,boolPauliConjugationSign]
    · have ha := hab.trans_lt h
      simp [ray,not_lt.mpr ha.le,ha.ne',not_lt.mpr h.le,h.ne',boolPauliConjugationSign]

theorem left_family (K : ℕ) : family (left (K:=K)) 1 := by
  refine family_of_sq (fun _ => finitePauliMatrix_mul_self _) ?_
  have h (i j : Fin K) (hij : i < j) : left i * left j = -(left j * left i) :=
    ray_anti K (Fin.le_def.mp hij.le) (by omega) j.isLt.le (by simp) (fun h => (hij.ne (Fin.ext h)).elim)
  intro i j hij
  rcases hij.lt_or_gt with hi|hi
  · exact h i j hi
  · rw [h j i hi,neg_neg]

theorem right_family (K : ℕ) : family (right (K:=K)) (-1) := by
  apply family_of_sq
  · intro i
    rw [right,smul_mul_assoc,mul_smul_comm,finitePauliMatrix_mul_self,smul_smul,
      neg_mul_neg,Complex.I_mul_I,neg_one_smul]
  · have h (i j : Fin K) (hij : i < j) : right i * right j = -(right j * right i) := by
      have he := ray_anti K (a:=i.val+1) (b:=j.val+1) (u:=1) (v:=1) (by omega)
        (by omega) j.isLt one_ne_zero (by omega)
      simp only [right,smul_mul_assoc,mul_smul_comm,he,smul_neg]
    intro i j hij
    rcases hij.lt_or_gt with hi|hi
    · exact h i j hi
    · rw [h j i hi,neg_neg]

theorem left_right (K : ℕ) : cross (left (K:=K)) right := by
  intro i j
  apply add_eq_zero_iff_eq_neg.mpr
  rw [right,mul_smul_comm,smul_mul_assoc,←smul_neg]
  apply congrArg ((-Complex.I) • ·)
  rcases le_or_gt i.val (j.val+1) with h|h
  · exact ray_anti K h (by omega) j.isLt one_ne_zero (by simp)
  · have he := ray_anti K (u:=1) (v:=2) h.le (by omega) i.isLt.le (by simp) (by simp)
    rw [left,he,neg_neg]

#print axioms left_family
#print axioms right_family
#print axioms left_right
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames.Majorana
