import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs.Isolated
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs.Rows
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Physical
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PauliContextuality
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliNoncontextualCircuit

/-! # Longitudinal Gibbs responses in a finite open chain

Vary the onsite terms and the bonds whose left endpoint lies in
the first q sites. Turning off those bonds leaves q spins
whose thermal averages are independent of the exterior. -/

open Matrix Finset Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
noncomputable section
open Repulsion UniformResponse SpectralJets.MomentResponse.FiniteDates
open SpectralJets.MomentResponse.LinearSections
variable {n q : ℕ} {B : ℝ}

def origin : PathLabel n → ℕ
  | .inl (i,_) => i.val
  | .inr (e,_) => e.val

def axis (q : ℕ) : Coeff n
  | .inl (i,a) => if i.val<q ∧ a=2 then (q:ℝ)^3*i.val else 0
  | .inr _ => 0

def replace (q : ℕ) (x g : Coeff n) : Coeff n :=
  fun l => if origin l < q then g l else x l

def witness (q : ℕ) (x : Coeff n) := replace q x (axis q)

def site (hq : q≤n+2) (i : Fin q) : Fin (n+2) := ⟨i.val,i.isLt.trans_le hq⟩

def column (hq : q≤n+2) (i : Fin q) : Matrix (Index n) (Index n) ℂ :=
  if i.val=0 then 1 else 1 - finitePauliMatrix (onsiteWord (site hq i) 2)

theorem column_hermitian (hq : q≤n+2) (i : Fin q) :
    (column hq i).IsHermitian := by
  rw [column]
  split
  · exact Matrix.isHermitian_one
  · exact Matrix.isHermitian_one.sub (finitePauliMatrix_isHermitian _)

theorem column_norm (hq : q≤n+2) (i : Fin q) : ‖column hq i‖≤2 := by
  rw [column]
  split
  · rw [norm_one];norm_num
  exact (norm_sub_le ..).trans_eq (by rw [norm_one,norm_finitePauliMatrix];norm_num)

private theorem other_site (x : Coeff n) (hq : q≤n+2) (i : Fin q)
    (l : PathLabel n) (hl : l≠.inl (site hq i,2)) :
    pathWord l (site hq i)=none ∨ witness q x l=0 := by
  rcases l with ⟨j,a⟩|⟨e,ab⟩
  · by_cases h : site hq i=j
    · subst j
      have ha : a≠2 := fun h => hl (by rw [h])
      exact Or.inr (by simp [witness,replace,origin,site,i.isLt,axis,ha])
    exact Or.inl (by simp [pathWord,onsiteWord,h])
  by_cases h : e.val<q
  · exact Or.inr (by simp [witness,replace,origin,h,axis])
  have h₁ : site hq i≠e.castSucc := by
    intro he
    have : i.val=e.val := congrArg Fin.val he
    omega
  have h₂ : site hq i≠e.succ := by
    intro he
    have : i.val=e.val+1 := congrArg Fin.val he
    omega
  exact Or.inl (by simp [pathWord,couplingWord,h₁,h₂])

theorem isolated_site (x : Coeff n) (hq : q≤n+2) (i : Fin q) :
    let A := (generator (witness q x)).val
    let X := finitePauliMatrix (onsiteWord (site hq i) 0)
    let Z := finitePauliMatrix (onsiteWord (site hq i) 2)
    ∃ W, A=W+strength i • Z ∧ Commute X W ∧ Commute W Z := by
  intro A X Z
  let j := site hq i
  let l : PathLabel n := .inl (j,2)
  let y := witness q x
  let T (l : PathLabel n) := (y l:ℂ) • finitePauliMatrix (pathWord l)
  let W := ∑ p ∈ univ.erase l, T p
  have hc (a : Fin 3) : Commute (finitePauliMatrix (onsiteWord j a)) W := by
    change finitePauliMatrix (onsiteWord j a)*W=W*finitePauliMatrix (onsiteWord j a)
    dsimp only [W]
    rw [Matrix.mul_sum,Matrix.sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rcases other_site x hq i p (ne_of_mem_erase hp) with h|h
    · have hh : Commute (finitePauliMatrix (onsiteWord j a))
          (finitePauliMatrix (pathWord p)) := by
        rw [finitePauli_commute_iff_sign]
        change finitePauliConjugationSign (singlePauliAxisLabel j a) _=1
        rw [finitePauliConjugationSign_singlePauliAxisLabel,h]
        rfl
      exact (hh.smul_right (y p:ℂ)).eq
    have hy : y p=0 := h
    rw [show T p=0 by simp [T,hy],mul_zero,zero_mul]
  refine ⟨W,?_,hc 0,(hc 2).symm⟩
  have hl : y l=strength i := by
    simp [y,witness,replace,l,j,site,origin,i.isLt,axis,strength]
  change pathHamiltonian (WithLp.toLp 2 y)=_
  rw [pathHamiltonian_eq_sum]
  change ∑ p, T p=_
  rw [←sum_erase_add _ _ (mem_univ l)]
  have he : T l=strength i • Z := by
    rw [T,hl,Complex.coe_smul]
    rfl
  rw [he]

def profile (hq : q≤n+2) (B : ℝ) (x : Coeff n) :=
  averages (generator x).val (column hq) B

theorem calibration (x : Coeff n) (hq : q≤n+2) (hB : 1≤B) (hb : B≤q) :
    Calibrated B (profile hq B (witness q x)) := by
  intro i j
  let β := temperature B i
  have h := temperature_bounds hB hb i
  have hβ : 0≤β := zero_le_one.trans (hB.trans h.1)
  let A := generator (witness q x)
  change Real.exp (-cost B i j) ≤ inserted A.val (column hq j) β/denominator A.val β ∧
    inserted A.val (column hq j) β/denominator A.val β ≤ 2*Real.exp (-cost B i j)
  by_cases hj : j.val=0
  · have hz : cost B i j=0 := by simp [cost,strength,hj]
    have hd : inserted A.val (column hq j) β=denominator A.val β := by
      rw [column,if_pos hj,inserted,mul_one,denominator]
    rw [hd,hz,div_self (denominator_pos A.2.isHermitian β).ne']
    norm_num
  obtain ⟨W,he,hx,hz⟩ := isolated_site x hq j
  have ha := finitePauliMatrix_anticommute_of_not_commute _ _
    (show ¬Commute (finitePauliMatrix (onsiteWord (site hq j) 0))
        (finitePauliMatrix (onsiteWord (site hq j) 2)) by
      rw [commute_onsitePauli_iff]
      simp)
  rw [column,if_neg hj,isolated_weight A.2.isHermitian he
    (finitePauliMatrix_mul_self _) (finitePauliMatrix_mul_self _) hx hz ha]
  exact weight_bounds (x:=2*β*strength j)
    (mul_nonneg (mul_nonneg two_pos.le hβ) (strength_bounds j).1)

#print axioms calibration

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
