import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.SheetVectors
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.DisjointSites

/-! # An active eigenphase common to all exterior sheets -/

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators
noncomputable section
variable {K : ℕ}
private abbrev Bits (K : ℕ) := Fin K→Bool

/-- A supported physical unitary restricts to one unitary on the active register. -/
theorem active_unitary (S : Finset (Fin K)) {Y : Matrix (Bits K) (Bits K) ℂ}
    (hs : IsSiteSupported S Y) (hu : Y∈unitary _) :
    ∃ A : unitary (Matrix (S→Bool) (S→Bool) ℂ), Y=liftLocalMatrix S A.val := by
  obtain ⟨A,rfl⟩ := exists_liftLocalMatrix_of_isSiteSupported hs
  let e := configurationSplitEquiv (fun _ : Fin K => Bool) S
  let Φ := Matrix.reindexAlgEquiv ℂ ℂ e
  have hh := (Unitary.mem_iff.mp hu).2
  have ht : Φ (liftLocalMatrix S A)*star (Φ (liftLocalMatrix S A))=1 := by
    rw [show star (Φ (liftLocalMatrix S A))=Φ (star (liftLocalMatrix S A)) from rfl,
      ←map_mul,hh,map_one]
  rw [show Φ (liftLocalMatrix S A)=_ from reindex_liftLocalMatrix_eq_kronecker_one S A,
    Matrix.star_eq_conjTranspose,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ←Matrix.mul_kronecker_mul,Matrix.mul_one] at ht
  refine ⟨⟨A,Matrix.mem_unitaryGroup_iff.mpr ?_⟩,rfl⟩
  let q : OutsideConfiguration (fun _ : Fin K => Bool) S := fun _ => false
  ext i j
  have he := congrArg (fun X : Matrix ((S→Bool) × _) ((S→Bool) × _) ℂ => X (i,q) (j,q)) ht
  simpa [Matrix.kroneckerMap_apply,Matrix.one_apply,Matrix.star_eq_conjTranspose] using he

/-- The same local vector compares a unitary circuit with a unitary
active propagator when transported to any exterior configuration. -/
theorem relative_eigenvector {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    (V A : unitary (Matrix J J ℂ)) :
    ∃ (ζ : ℂ) (v : EuclideanSpace ℂ J), ‖ζ‖=1 ∧ v≠0 ∧
      toEuclideanCLM (𝕜:=ℂ) A.val v=ζ • toEuclideanCLM (𝕜:=ℂ) V.val v := by
  let Φ := toEuclideanCLM (n:=J) (𝕜:=ℂ)
  let B := star V*A
  have hb := Unitary.map_mem Φ B.2
  obtain ⟨v,z,hv,he,hz⟩ := exists_unimodular_eigenvector (Unitary.linearIsometryEquiv ⟨_,hb⟩)
  have h : Φ B.val v=z • v := he
  have hleft : V.val*B.val=A.val := by
    change V.val*(star V.val*A.val)=A.val
    rw [←mul_assoc,(Unitary.mem_iff.mp V.2).2,one_mul]
  have hh := congrArg (fun x => Φ V.val x) h
  change (Φ V.val*Φ B.val) v=Φ V.val (z • v) at hh
  rw [←map_mul,hleft,map_smul] at hh
  exact ⟨z,v,hz,hv,hh⟩

end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators
