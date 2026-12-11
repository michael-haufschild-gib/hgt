import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Doublets.DomainWalls
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Logic.Equiv.Fintype

/-! # The parity of an arbitrary set of energy bits as one physical spin -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
open Doublets
noncomputable section

/-- The left endpoint spin followed by the wall indicators. -/
def wallCode {n : ℕ} (x : Fin (n+1)→Bool) : Fin (n+1)→Bool :=
  Fin.cons (α:=fun _ => Bool) (x 0) (walls x)

private theorem code_injective (n : ℕ) : Function.Injective (wallCode (n:=n)) := by
  intro x y h
  have h0 : x 0=y 0 := by simpa only [wallCode,Fin.cons_zero] using congrFun h 0
  have hw : walls x=walls y := by
    funext i
    simpa only [wallCode,Fin.cons_succ] using congrFun h i.succ
  rcases (walls_eq_iff ..).mp hw with hxy|hxy
  · exact hxy
  · rw [hxy] at h0
    cases he : y 0 <;> simp [reverseSpins,he] at h0

/-- Arbitrary assignments of binary significance preserve bijectivity. -/
def codeEquiv {n : ℕ} (p : Equiv.Perm (Fin (n+1))) : Equiv.Perm (Fin (n+1)→Bool) :=
  Equiv.ofBijective (fun x => wallCode x ∘ p) (by
    have hi : Function.Injective (fun x => wallCode x ∘ p) := by
      intro x y h
      exact code_injective n (funext fun i => by
        simpa only [Function.comp_apply,Equiv.apply_symm_apply] using congrFun h (p.symm i))
    exact ⟨hi,Finite.injective_iff_surjective.mp hi⟩)

/-- At each internal vertex the two appearances of its sign cancel. -/
theorem prefix_parity {n : ℕ} (x : Fin (n+1)→Bool) (i : Fin (n+1)) :
    zSetSign (Iic i) (wallCode x)=zSetSign {i} x := by
  induction i using Fin.induction with
  | zero =>
    have hz : Iic (0 : Fin (n+1))={0} := by ext j; simp
    simp [hz,zSetSign,wallCode]
  | succ j ih =>
    have hs : Iic j.succ=insert j.succ (Iic j.castSucc) := by
      ext k
      simp only [mem_Iic,mem_insert,Fin.le_def,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
      omega
    have hn : j.succ∉Iic j.castSucc := fun h => Fin.castSucc_lt_succ.not_ge (mem_Iic.mp h)
    rw [hs,zSetSign,prod_insert hn]
    rw [show (∏ t∈Iic j.castSucc,if wallCode x t then (-1:ℝ) else 1)=zSetSign {j.castSucc} x from ih]
    simp only [zSetSign,prod_singleton,wallCode,Fin.cons_succ,walls]
    cases x j.castSucc <;> cases x j.succ <;> simp

/-- Put precisely the requested logical bits in an initial segment of the
wall code. Their product is an onsite sign at the end of the segment. -/
theorem place_character {n : ℕ} (S : Finset (Fin (n+1))) (hS : S.Nonempty) :
    ∃ p : Equiv.Perm (Fin (n+1)), ∃ i : Fin (n+1), ∀ x,
      zSetSign S (codeEquiv p x)=zSetSign {i} x := by
  have hpos := card_pos.mpr hS
  have hle : S.card≤n+1 := by simpa only [Fintype.card_fin] using card_le_univ S
  let i : Fin (n+1) := ⟨S.card-1,by omega⟩
  have hcard : S.card=(Iic i).card := by rw [Fin.card_Iic]; dsimp only [i]; omega
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_map_finset_eq S (Iic i) hcard
  refine ⟨p,i,fun x => ?_⟩
  rw [←prefix_parity,←hp]
  simp only [zSetSign,prod_map,Equiv.toEmbedding_apply]
  rfl

#print axioms place_character
end
end GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
