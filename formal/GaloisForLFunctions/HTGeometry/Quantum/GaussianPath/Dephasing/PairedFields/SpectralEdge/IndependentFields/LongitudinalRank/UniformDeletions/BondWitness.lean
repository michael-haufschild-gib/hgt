import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.UniformDeletions.SpinFaces
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.DiagonalPhases
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Doublets.PathSymmetry

/-! # One physical diagonal bond separates clock and onsite responses -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.UniformDeletions
open SpanningDensity
noncomputable section
private abbrev Bits (K : ℕ) := Fin K→Bool

private def withBond (n : ℕ) : PathShell n := WithLp.toLp 2 fun l => match l with
  | .inl (i,a) => if a=2 then (3:ℝ)^i.val else 0
  | .inr (e,ab) => if ab=(2,2) ∧ e=0 then 1/8 else 0

private def bond (i j : Fin K) (x : Bits K) := spin (x i)*spin (x j)/8

private theorem bond_bound (i j : Fin K) (x : Bits K) : |bond i j x|≤1/8 := by
  cases hx : x i <;> cases hy : x j <;> norm_num [bond,spin,hx,hy]

private theorem mixed_fields (w : Fin K→ℝ) (i j : Fin K) (hij : i≠j) (x : Bits K) :
    Walsh.transverseEnergy w x-Walsh.transverseEnergy w (flip i x)-
      (Walsh.transverseEnergy w (flip j x)-Walsh.transverseEnergy w (flip i (flip j x)))=0 := by
  simp only [Walsh.transverseEnergy,←sum_sub_distrib]
  apply sum_eq_zero
  intro k _
  by_cases hi : k=i
  · subst k; simp [flip,hij]
  · simp [flip,hi]

/-- A diagonal nearest-neighbour Hamiltonian with simple spectrum whose
onsite responses span all K directions, even after arbitrary affine
retiming and deletion of fewer than a quarter of the levels. -/
theorem diagonal_quarter_witness (n : ℕ) :
    ∃ (u : PathShell n) (E : Bits (n+2)→ℝ), Function.Injective E ∧
      pathHamiltonian u=diagonal (fun x => (E x:ℂ)) ∧
      ∀ T : Finset (Bits (n+2)), 4*T.card<Fintype.card (Bits (n+2)) →
        ∀ (b d : ℂ) (v : Fin (n+2)→ℂ),
          (∀ x∉T, b+d*(E x:ℂ)+(∑ k, (if x k then (1:ℂ) else 0)*v k)=0) →
            d=0 ∧ (∀ k, v k=0) ∧ b=0 := by
  classical
  let e : Fin (n+1) := 0
  let i := e.castSucc
  let j := e.succ
  have hij : i≠j := by intro h; have hv := congrArg Fin.val h; simp [i,j] at hv
  let w (k : ℕ) := (3:ℝ)^k
  let F := Walsh.transverseEnergy (fun k : Fin (n+2) => w k.val)
  let E (x : Bits (n+2)) := F x+bond i j x
  refine ⟨withBond n,E,?_ ,?_,?_⟩
  · intro x y hh
    by_contra hn
    have hs := Walsh.transverseEnergy_separated (w:=w) (fun _ => by dsimp [w]; positivity)
      (fun k => by simp only [w,pow_succ,mul_comm (3:ℝ),le_refl]) x y hn
    have hdiff : F x-F y=bond i j y-bond i j x := by dsimp only [E] at hh; linarith only [hh]
    change w 0≤|F x-F y| at hs
    rw [hdiff,show w 0=1 by simp [w]] at hs
    linarith only [hs,(abs_sub _ _).trans (add_le_add (bond_bound i j y) (bond_bound i j x))]
  · rw [pathHamiltonian_eq_diagonal _ (by
      rintro (⟨k,a⟩|⟨k,ab⟩) h
      · exact if_neg h
      · exact if_neg fun h' => h h'.1)]
    apply congrArg Matrix.diagonal
    funext x
    apply congrArg Complex.ofReal
    have ho (k : Fin (n+2)) : withBond n (.inl (k,2))=w k.val := by simp [withBond,w]
    have hb (k : Fin (n+1)) : withBond n (.inr (k,2,2))=(if k=e then (1/8:ℝ) else 0) := by
      simp [withBond,e]
    change pathDiagEnergy (withBond n) x=F x+bond i j x
    simp only [pathDiagEnergy,ho,hb,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    congr 1
    · apply sum_congr rfl
      intro k _
      cases hk : x k <;> simp [zSetSign,hk]
    · simp only [bond,zSetSign,prod_insert (notMem_singleton.mpr hij),prod_singleton,spin,i,j]
      ring
  · intro T hT b d v h
    apply quarter_affine_kernel (fun x => (E x:ℂ)) i j hij _ T hT b d v h
    intro x hz
    have hreal : E x-E (flip i x)-(E (flip j x)-E (flip i (flip j x)))=0 := by exact_mod_cast hz
    have hlin := mixed_fields (fun k : Fin (n+2) => w k.val) i j hij x
    change F x-F (flip i x)-(F (flip j x)-F (flip i (flip j x)))=0 at hlin
    have hbad : bond i j x-bond i j (flip i x)-
        (bond i j (flip j x)-bond i j (flip i (flip j x)))=0 := by
      dsimp only [E] at hreal
      linarith only [hreal,hlin]
    cases hx : x i <;> cases hy : x j <;> norm_num [bond,flip,hij,hij.symm,hx,hy,spin] at hbad

#print axioms diagonal_quarter_witness
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.UniformDeletions
