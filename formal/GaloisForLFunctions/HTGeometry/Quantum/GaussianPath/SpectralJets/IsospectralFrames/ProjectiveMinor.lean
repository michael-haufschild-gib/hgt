import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.Witness
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.Selection

/-! # Full rank at the dyadic chain with one common derivative basis -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
noncomputable section
variable {K : ℕ}

abbrev Rows (K : ℕ) := Fin (2^K) → Option (List (Coordinates K))

def matrix (w : Rows K) (x : Coordinates K → ℝ) : Square (2^K) :=
  Matrix.of fun i j => (w i).elim 1 (fun v => realMixed v (fun y => levels K y j) x)

/-- One constant row and nonempty words ending at an onsite Z field. -/
def short (w : Rows K) : Prop :=
  (∃! i, w i = none) ∧ ∀ i v, v ∈ w i →
    ∃ (a : Fin K) (u : List (Coordinates K)), u.length ≤ K/2 ∧ v = u ++ [onsiteZ a]

theorem short.bound {w : Rows K} (h : short w) (i v) (hv : v ∈ w i) :
    v.length ≤ K/2+1 := by
  obtain ⟨a,u,hu,rfl⟩ := h.2 i v hv
  rw [List.length_append,List.length_singleton]
  exact Nat.succ_le_succ hu

/-- Select a single set of words, independent of the charge. -/
theorem witness_minor (K : ℕ) : ∃ w : Rows K, short w ∧ (matrix w (witness K)).det ≠ 0 := by
  let d := 2^K-1
  let e : Fin (d+1) ≃ Fin (2^K) := finCongr (Nat.sub_add_cancel (Nat.two_pow_pos K))
  let I := Fin K × {u : List (Coordinates K) // u.length ≤ K/2}
  let word := fun a : I => a.2.val ++ [onsiteZ a.1]
  let f := fun (a : I) (j : Fin (d+1)) =>
    realMixed (word a) (fun y => levels K y (e j)) (witness K)
  have hs (c : Fin (d+1) → ℝ) (hc : c ≠ 0) (hz : ∑ j, c j = 0) :
      ∃ a, ∑ j, c j * f a j ≠ 0 := by
    have hn : c ∘ e.symm ≠ 0 := fun h => hc (funext fun j => by
      simpa only [Function.comp_apply,Equiv.symm_apply_apply,Pi.zero_apply] using congrFun h (e j))
    obtain ⟨i,u,hu,hm⟩ := witness_separates (c ∘ e.symm) hn ((e.symm.sum_comp c).trans hz)
    rw [←Equiv.sum_comp e (fun j => (c ∘ e.symm) j *
      realMixed (u ++ [onsiteZ i]) (fun θ => levels K θ j) (witness K))] at hm
    simp only [Function.comp_apply,Equiv.symm_apply_apply] at hm
    exact ⟨(i,⟨u,hu⟩),hm⟩
  obtain ⟨a,ha⟩ := select_projective f hs
  let b : Fin (d+1) → Option (List (Coordinates K)) := Fin.cons none fun i => some (word (a i))
  let w : Rows K := b ∘ e.symm
  have hw (i) : w (e i) = b i := by simp only [w,Function.comp_apply,Equiv.symm_apply_apply]
  refine ⟨w,⟨⟨e 0,hw 0,?_⟩,?_⟩,?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    change w (e j) = none → e j = e 0
    rw [hw]
    refine Fin.cases (fun _ => rfl) (fun j => ?_) j
    simp [b]
  · intro i v
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [hw]
    refine Fin.cases (by simp [b]) (fun j => ?_) j
    rw [show b j.succ = some (word (a j)) from rfl]
    exact fun hv => ⟨(a j).1,(a j).2.val,(a j).2.property,(Option.some.inj hv).symm⟩
  · rw [←Matrix.det_submatrix_equiv_self e]
    have he : (matrix w (witness K)).submatrix e e =
        Matrix.of (Fin.cons (fun _ => (1:ℝ)) (fun i j => f (a i) j)) := by
      ext i j
      simp only [submatrix_apply,matrix,of_apply,hw]
      exact Fin.cases rfl (fun _ => rfl) i
    rwa [he]

#print axioms witness_minor
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
