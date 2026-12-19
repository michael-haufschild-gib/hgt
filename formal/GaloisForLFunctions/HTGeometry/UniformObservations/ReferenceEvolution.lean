import GaloisForLFunctions.HTGeometry.UniformObservations.PointedAction
import GaloisForLFunctions.HTGeometry.UniformObservations.Clock
import GaloisForLFunctions.HTGeometry.RealCharacterExp

/-!
# Continuous evolution relative to one event

Every continuous one-parameter family of mutually consistent reference
steps has two angular velocities, one for each recovered end. On a square
they must coincide. Conversely every such choice is realized, with no
Hamiltonian, generator, or differentiability assumption in the tests.
-/

open Complex
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Motion

open Mixture

variable {E : Type*}

abbrev Path (E : Type*) := ℝ → (E → ℂ) →ₗ[ℂ] (E → ℂ)

/-- Only the additive time law and continuity of all readings are added
to the symmetry and membership requirements on individual steps. -/
def Evolves (B : Set (E → ℂ)) (p : E → ℂ) (U : Path E) : Prop :=
  (∀ t, Step B p (U t)) ∧ (∀ s t z, U (s+t) z = U s (U t z)) ∧
    ∀ z x, Continuous (fun t => U t z x)

theorem norm_phase (t a : ℝ) : normSq (oscillation t a) = 1 := by
  rw [oscillation,normSq_eq_norm_sq,norm_exp_ofReal_mul_I,one_pow]

theorem zero_phase (t : ℝ) : oscillation t 0 = 1 := by
  rw [oscillation,mul_zero,ofReal_zero,zero_mul,Complex.exp_zero]

theorem phase_sum (t a b : ℝ) :
    oscillation t (a+b) = oscillation t a * oscillation t b := by
  rw [oscillation,mul_add,ofReal_add,add_mul,Complex.exp_add]
  rfl

theorem continuous_phase (a : ℝ) : Continuous (fun t => oscillation t a) :=
  (Continuous.mul (continuous_ofReal.comp (continuous_id.mul continuous_const))
    continuous_const).cexp

variable {N : Set (Set E)} {m : E → E → E} (h : Binary.Responds N m)
    {o : E} {U : Path E}

def rotation (o : E) (a b : ℝ) : Path E :=
  fun t => pivot h o (oscillation t a) (oscillation t b)

def energy (o : E) (a b : ℝ) (x : E) :=
  (if h.roles.row x = h.roles.row o then 0 else a) +
  (if h.roles.col x = h.roles.col o then 0 else b)

theorem rotation_at (o : E) (a b t : ℝ) (z : E → ℂ) (x : E) :
    rotation h o a b t z x = oscillation t (energy h o a b x) * z x := by
  rw [rotation,pivot_at,weightsAt,energy,phase_sum,liftPhase,liftPhase]
  split_ifs <;> simp only [zero_phase]

theorem energy_self (o : E) (a b : ℝ) : energy h o a b o = 0 := by simp [energy]

theorem rotation_zero (o : E) (a b : ℝ) (z : E → ℂ) :
    rotation h o a b 0 z = z := by
  funext x
  rw [rotation_at,oscillation,zero_mul,ofReal_zero,zero_mul,Complex.exp_zero,one_mul]

variable [Fintype E]

theorem evolves (o : E) (a b : ℝ) (g : Fintype.card h.roles.L = Fintype.card h.roles.R → a = b) :
    Evolves (accepted (returned N)) (point o) (rotation h o a b) := by
  refine ⟨fun t => allowed h _ (norm_phase t a) (norm_phase t b)
    (fun e => congrArg _ (g e)),?_,?_⟩
  · intro s t z
    rw [rotation,rotation,rotation,pivot_product,oscillation_add,oscillation_add]
  intro z x
  simp only [rotation_at]
  exact (continuous_phase _).mul continuous_const

include h in
theorem Evolves.character (g : Evolves (accepted (returned N)) (point o) U) (x : E) :
    ∃ a : ℝ, ∀ t, U t (point x) x = oscillation t a := by
  let f := fun t => U t (point x) x
  have eigen (t : ℝ) : U t (point x) = f t • point x ∧ normSq (f t) = 1 := by
    obtain ⟨w,eq⟩ := Based.diagonal h (g.1 t).1
    have k := (g.1 t).2.2
    rw [eq,keeps_mult_iff h] at k
    have a : f t = w x := by rw [show f t = U t (point x) x from rfl,eq,mult_at,point_self,mul_one]
    rw [a,eq,mult_point]
    exact ⟨rfl,k.1 _⟩
  have additive (s t : ℝ) : f (s+t) = f s * f t := by
    change U (s+t) (point x) x = _
    rw [g.2.1,(eigen t).1,LinearMap.map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  have unit (t : ℝ) : ‖f t‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← normSq_eq_norm_sq,(eigen t).2,one_pow]
  obtain ⟨a,r⟩ := GaloisForLFunctions.exists_exp_of_continuous_character
    (g.2.2 (point x) x) additive unit
  exact ⟨a,fun t => by rw [oscillation,mul_comm t a]; exact r t⟩

/-- A phase absent from the action can be assigned frequency zero. -/
private theorem choose_rate {P : Prop} (f : ℝ → ℂ)
    (g : P → ∃ a : ℝ, ∀ t, f t = oscillation t a) :
    ∃ a : ℝ, P → ∀ t, f t = oscillation t a := by
  by_cases p : P
  · obtain ⟨a,e⟩ := g p
    exact ⟨a,fun _ => e⟩
  exact ⟨0,fun e => (p e).elim⟩

private theorem rate_pair {P Q D : Prop} (f g : ℝ → ℂ)
    (a : P → ∃ s : ℝ, ∀ t, f t = oscillation t s)
    (b : Q → ∃ s : ℝ, ∀ t, g t = oscillation t s) (d : D → ∀ t, f t = g t) :
    ∃ u v : ℝ, (D → u = v) ∧ (P → ∀ t, f t = oscillation t u) ∧
      (Q → ∀ t, g t = oscillation t v) := by
  obtain ⟨u,r⟩ := choose_rate f a
  obtain ⟨v,s⟩ := choose_rate g b
  by_cases e : D
  · by_cases x : P
    · exact ⟨u,u,fun _ => rfl,r,fun _ t => (d e t).symm.trans (r x t)⟩
    exact ⟨v,v,fun _ => rfl,fun p => (x p).elim,s⟩
  exact ⟨u,v,fun p => (e p).elim,r,s⟩

theorem evolves_iff (o : E) (U : Path E) :
    Evolves (accepted (returned N)) (point o) U ↔
    ∃ a b : ℝ, (Fintype.card h.roles.L = Fintype.card h.roles.R → a = b) ∧
      U = rotation h o a b := by
  refine ⟨fun g => ?_,?_⟩
  · choose f k _ _ d act using fun t => Step.form h (g.1 t)
    have l : (∃ x, h.roles.row x ≠ h.roles.row o) →
        ∃ a : ℝ, ∀ t, f t = oscillation t a := by
      rintro ⟨x,n⟩
      obtain ⟨a,r⟩ := Evolves.character h g (m x o)
      refine ⟨a,fun t => ?_⟩
      simpa only [act,pivot_at,on_row_change h _ _ n,point_self,mul_one] using r t
    have r : (∃ x, h.roles.col x ≠ h.roles.col o) →
        ∃ b : ℝ, ∀ t, k t = oscillation t b := by
      rintro ⟨x,n⟩
      obtain ⟨b,r⟩ := Evolves.character h g (m o x)
      refine ⟨b,fun t => ?_⟩
      simpa only [act,pivot_at,on_col_change h _ _ n,point_self,mul_one] using r t
    obtain ⟨a,b,e,u,v⟩ := rate_pair (D := Fintype.card h.roles.L = Fintype.card h.roles.R)
      f k l r (fun eq t => d t eq)
    refine ⟨a,b,e,funext fun t => LinearMap.ext fun z => ?_⟩
    funext x
    rw [act,rotation,pivot_at,pivot_at,weightsAt,weightsAt]
    have fa : liftPhase (h.roles.row o) (f t) (h.roles.row x) =
        liftPhase (h.roles.row o) (oscillation t a) (h.roles.row x) := by
      rw [liftPhase,liftPhase]
      split
      · rfl
      · next n => exact u ⟨x,n⟩ t
    rw [fa]
    by_cases i : h.roles.col x = h.roles.col o
    · simp only [liftPhase,i,if_true]
    rw [v ⟨x,i⟩]
  rintro ⟨a,b,d,rfl⟩
  exact evolves h o a b d

#print axioms rotation_at
#print axioms rotation_zero
#print axioms evolves
#print axioms Evolves.character
#print axioms evolves_iff

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Motion
