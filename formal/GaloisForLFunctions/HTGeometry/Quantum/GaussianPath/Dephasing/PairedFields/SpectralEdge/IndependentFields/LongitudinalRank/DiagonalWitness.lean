import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.PowerTraces
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Doublets.PhysicalTraceWitness

/-! # Simple onsite fields and the spectral rank witness -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank
open SpectralJets SpectralJets.Doublets
noncomputable section

private def bitEnergy (K : ℕ) (s : Fin K→Bool) : ℂ :=
  (Walsh.transverseEnergy (fun i => (3:ℝ)^i.val) s:ℂ)

private theorem bitEnergy_injective (K : ℕ) : Function.Injective (bitEnergy K) := by
  intro s t h
  by_contra hn
  let w (i : ℕ) := (3:ℝ)^i
  have hs := Walsh.transverseEnergy_separated (w:=w) (fun _ => by dsimp [w]; positivity)
    (fun i => by simp only [w,pow_succ,mul_comm (3:ℝ),le_refl]) s t hn
  have he := Complex.ofReal_inj.mp h
  change w 0≤|Walsh.transverseEnergy _ s-Walsh.transverseEnergy _ t| at hs
  rw [he,sub_self,abs_zero] at hs
  exact (by norm_num [w] : ¬w 0≤0) hs

/-- Spectator spin assignments give distinct energies at each fixed
active pattern. The witness uses only physical onsite Z fields. -/
theorem numbered_bit_witness (n : ℕ) (S : Finset (Fin (n+2))) (g : ℕ)
    (hg : g+1<Fintype.card ({i : Fin (n+2) // i∉S}→Bool)) :
    let K := n+2
    let e := qubitConfigFin K
    let Q (j : Fin (2^K)) (i : S) := if e.symm j i then (1:ℂ) else 0
    ∃ E : Fin (2^K)→ℂ, (∃ θ, numberedBackground n θ=diagonal E) ∧ Function.Injective E ∧
      LinearIndependent ℂ (responseRows g E Q) := by
  classical
  intro K e Q
  let E (j : Fin (2^K)) := bitEnergy K (e.symm j)
  let x := longitudinalShell (n:=n) (fun i => (3:ℝ)^i.val)
  have hdiag : pathHamiltonian x=diagonal (bitEnergy K) := by
    rw [longitudinal_matrix]
    apply congrArg Matrix.diagonal
    funext s
    simp only [bitEnergy,fieldEnergy,Walsh.transverseEnergy,Complex.ofReal_sum]
    refine sum_congr rfl fun j _ => ?_
    cases s j <;> simp [Walsh.boolSign]
  refine ⟨E,⟨fun i => x (pathCoeffEquiv n i),?_⟩,(bitEnergy_injective K).comp e.symm.injective,?_⟩
  · rw [numberedBackground_eq,←reindex_pathHamiltonian x,hdiag]
    ext i j
    change diagonal _ (e.symm i) (e.symm j)=diagonal _ i j
    simp only [Matrix.diagonal_apply,e.symm.injective.eq_iff,E]
  · let d := Equiv.piEquivPiSubtypeProd (fun i : Fin K => i∈S) (fun _ => Bool)
    let f := d.symm.trans e
    let E' := E ∘ f
    have hi : Function.Injective E' :=
      (((bitEnergy_injective K).comp e.symm.injective).comp f.injective)
    have h := binary_response_independent g hg E' fun z => hi.comp (Prod.mk_right_injective z)
    let L := LinearMap.funLeft ℂ ℂ f
    apply LinearIndependent.of_comp L
    have hbit (x' : (S→Bool)×({i : Fin K // i∉S}→Bool)) (i : S) :
        Q (f x') i=(if x'.1 i then (1:ℂ) else 0) := by
      change (if e.symm (e (d.symm x')) i then (1:ℂ) else 0)=_
      have hx : d.symm x' i=x'.1 i := congrFun (congrArg Prod.fst (d.apply_symm_apply x')) i
      rw [Equiv.symm_apply_apply,hx]
    have heq : L ∘ responseRows g E Q=responseRows g E' (fun s i => if s.1 i then 1 else 0) := by
      funext r x'
      rcases r with k|⟨i,k⟩
      · rfl
      · change Q (f x') i*E (f x')^k.val=_
        rw [hbit]
        rfl
    rw [heq]
    exact h

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank
