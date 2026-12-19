import GaloisForLFunctions.HTGeometry.UniformObservations.AcceptanceRigidity

/-!
# Diagonal symmetries of the acceptance set

Preserving a yes/no set already preserves the scalar, even for a
linear endomorphism with no given inverse. The diagonal symmetries
are exactly products of one phase per row and one per column.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Motion

open Mixture Intrinsic

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def Keeps (B : Set V) (f : V → V) : Prop := ∀ z, f z ∈ B ↔ z ∈ B

/-- An endomorphism unaffected by all complex linear symmetries of B. -/
def Central (B : Set V) (T : V →ₗ[ℂ] V) : Prop :=
  ∀ e : V ≃ₗ[ℂ] V, Keeps B e → ∀ z, T (e z) = e (T z)

/-- The same requirement after one input is marked. -/
def Based (B : Set V) (p : V) (T : V →ₗ[ℂ] V) : Prop :=
  ∀ e : V ≃ₗ[ℂ] V, Keeps B e → e p = p → ∀ z, T (e z) = e (T z)

/-- A step fixes the reference and is itself compatible with the record.
No inverse is supplied. -/
def Step (B : Set V) (p : V) (T : V →ₗ[ℂ] V) : Prop :=
  Based B p T ∧ T p = p ∧ Keeps B T

variable {E : Type*} {N : Set (Set E)} {m : E → E → E}

def point (x : E) : E → ℂ := indicator {x}

def multiply (w : E → ℂ) : (E → ℂ) →ₗ[ℂ] (E → ℂ) where
  toFun z x := w x * z x
  map_add' z t := funext fun i => mul_add (w i) (z i) (t i)
  map_smul' c z := funext fun i => mul_left_comm (w i) c (z i)

theorem mult_at (w z : E → ℂ) (x : E) : multiply w z x = w x * z x := rfl

theorem mult_point (w : E → ℂ) (x : E) : multiply w (point x) = w x • point x := by
  funext y
  simp only [mult_at,point,indicator,Set.mem_singleton_iff,Pi.smul_apply,smul_eq_mul]
  split
  · next e => rw [e]
  rw [mul_zero,mul_zero]

theorem point_self (x : E) : point x x = 1 := by simp [point,indicator]

def UnitWeights (w : E → ℂ) : Prop := ∀ x, normSq (w x) = 1

def diagonalEquiv (w : E → ℂ) (h : UnitWeights w) : (E → ℂ) ≃ₗ[ℂ] (E → ℂ) where
  toFun := multiply w
  invFun := multiply (fun x => conj (w x))
  left_inv z := by
    funext x
    rw [mult_at,mult_at,← mul_assoc,mul_comm (conj (w x)),mul_conj,h,ofReal_one,one_mul]
  right_inv z := by
    funext x
    rw [mult_at,mult_at,← mul_assoc,mul_conj,h,ofReal_one,one_mul]
  map_add' := (multiply w).map_add
  map_smul' := (multiply w).map_smul

variable [Fintype E] (h : Binary.Responds N m) {w : E → ℂ} {T : (E → ℂ) →ₗ[ℂ] (E → ℂ)}

include h

theorem keeps_iff (T : (E → ℂ) →ₗ[ℂ] (E → ℂ)) :
    Keeps (accepted (returned N)) T ↔ ∀ z, returned N (T z) = returned N z := by
  refine ⟨fun f => ?_,fun f z => by simp only [accepted,Set.mem_setOf_eq,f]⟩
  have b := (closed h).reads
  have g : Reads (accepted (returned N)) (fun z => returned N (T z)) := by
    intro z
    obtain ⟨u,v,k⟩ := b (T z)
    refine ⟨u,v,fun r p => ?_⟩
    rw [← f,T.map_smul,k r p]
  exact fun z => congrFun (g.unique b) z

theorem keeps_mult_iff (w : E → ℂ) :
    Keeps (accepted (returned N)) (multiply w) ↔ UnitWeights w ∧ Fixed N w := by
  rw [keeps_iff h]
  constructor
  · intro f
    have u : UnitWeights w := by
      intro x
      have e := f (point x)
      rw [mult_point,point,Mixture.single,← one_smul ℂ (indicator {x}),Mixture.single,
        normSq_one,ofReal_inj] at e
      exact (sq_eq_sq₀ (normSq_nonneg _) zero_le_one).mp e
    refine ⟨u,?_⟩
    have one : Fixed N (fun _ => 1) := by
      intro x y
      rw [h.signal_eq]
    have v := (h.pairs.lossless.maximal_iff _).mpr one
    have same : multiply w (fun _ => 1) = w := funext fun _ => mul_one _
    have e := f (fun _ => 1)
    rw [same] at e
    apply (h.pairs.lossless.maximal_iff _).mp
    rw [e,v]
    simp only [mass,normSq_one,u _]
  rintro ⟨u,v⟩ z
  rw [returned_eq,returned_eq]
  refine sum_congr rfl fun ⟨x,y⟩ _ => ?_
  have prod : w (m x y) * w (m y x) = w x * w y := (h.signal_eq w x y).symm.trans (v x y)
  change signal N (multiply w z) x y * conj (multiply w z x * multiply w z y) =
    signal N z x y * conj (z x * z y)
  rw [h.signal_eq,h.signal_eq,mult_at,mult_at,mult_at,mult_at,
    mul_mul_mul_comm (w (m x y)),prod,mul_mul_mul_comm (w x) (z x),
    map_mul,mul_mul_mul_comm (w x * w y),mul_conj,normSq_mul,u,u,
    one_mul,ofReal_one,one_mul]

omit [Fintype E] in
theorem row_mix (x y : E) : h.roles.row (m x y) = h.roles.row x :=
  (Quotient.sound (h.incident x y).1).symm

omit [Fintype E] in
theorem col_mix (x y : E) : h.roles.col (m x y) = h.roles.col y :=
  (Quotient.sound (h.incident x y).2).symm

theorem phases (r : h.roles.L → ℂ) (c : h.roles.R → ℂ) (ur : UnitWeights r) (uc : UnitWeights c) :
    Keeps (accepted (returned N)) (multiply (fun x => r (h.roles.row x) * c (h.roles.col x))) := by
  rw [keeps_mult_iff h]
  refine ⟨fun x => by rw [normSq_mul,ur,uc,mul_one],fun x y => ?_⟩
  simp only [h.signal_eq,row_mix h,col_mix h]
  ac_rfl

theorem phases_iff (o : E) (w : E → ℂ) :
    Keeps (accepted (returned N)) (multiply w) ↔
    ∃ (r : h.roles.L → ℂ) (c : h.roles.R → ℂ),
      UnitWeights r ∧ UnitWeights c ∧ ∀ x, w x = r (h.roles.row x) * c (h.roles.col x) := by
  refine ⟨fun f => ?_,?_⟩
  · obtain ⟨u,g⟩ := (keeps_mult_iff h _).mp f
    refine ⟨fun i => w (h.chart.symm (i,h.roles.col o)),
      fun j => w (h.chart.symm (h.roles.row o,j)) * conj (w o),fun _ => u _,
      fun _ => by rw [normSq_mul,normSq_conj,u,u,mul_one],fun x => ?_⟩
    dsimp only
    rw [← h.chart_mix,← h.chart_mix,h.chart.symm_apply_apply,h.chart.symm_apply_apply,
      ← mul_assoc,← h.signal_eq,g,mul_assoc,mul_conj,u,ofReal_one,mul_one]
  rintro ⟨r,c,p,q,g⟩
  rw [funext g]
  exact phases h _ _ p q

#print axioms keeps_iff
#print axioms keeps_mult_iff
#print axioms phases
#print axioms phases_iff

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Motion
