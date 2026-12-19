import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar.Grid
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.SinglePreparation
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.ScalarResponse

/-!
# Sharp scalar inversion of a commensurate spectrum

One completed moment of one fixed integer-ratio preparation identifies
every spectrum of a prescribed grid width, up to an affine change of
energy. The competing spectrum is arbitrary. Already on three labels,
all populations and all lower orders fail in the worst case.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Scalar

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

private theorem reads_polynomial {w : X → ℝ} {m : ℕ} (a : UniversalAt w m)
    (E F : X → ℝ) :
    SameLimit E F w m ↔ polynomial (levels E) m = polynomial (levels F) m :=
  (a E F).trans populations_iff

/-- An affine reparametrization with a nonzero slope preserves the
clock up to origin of energy, speed and time orientation. -/
def SameScale (E F : X → ℝ) := ∃ c r : ℝ, r ≠ 0 ∧ ∀ i, F i = c + r*E i

private theorem scale_grid {m : ℕ} (p : 0 < m) (u : X → ℕ)
    (width : ∀ i j, u i - u j ≤ m) (F : X → ℝ) (b r : ℝ) :
    let E := fun i => b + r*u i
    polynomial (levels E) m = polynomial (levels F) m ↔ SameScale E F := by
  let E := fun i => b + r*u i
  refine ⟨fun h => ?_,fun ⟨_,_,nz,d⟩ => affine_polynomial nz d m⟩
  by_cases d : r = 0
  · obtain ⟨i⟩ := (inferInstance : Nonempty X)
    refine ⟨F i-b,1,one_ne_zero,fun j => ?_⟩
    have a := pairs_at h p j i (by simp [d])
    simp [d,a]
  have e : polynomial (levels (fun i => (u i:ℝ))) m = polynomial (levels E) m :=
    affine_polynomial (c := b) d (fun _ => rfl) _
  obtain ⟨c,s,g,q⟩ := (grid_polynomial u p width).mp (e.trans h)
  refine ⟨c-(s/r)*b,s/r,div_ne_zero g d,fun i => ?_⟩
  rw [q]
  field_simp
  ring

/-- A single state and a single order suffice for every arithmetic
table of at most m+1 steps on these labels. Both the origin and the
spacing are unknown. Degenerate spacings and repeated labels are allowed. -/
theorem grid_scalar (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X] (m : ℕ) :
    ∃ v : X → ℕ, (∀ i, 0 < v i) ∧
      let w := normalize (fun i => (v i:ℝ))
      Preparation w ∧
      ∀ (u : X → Fin (m+2)) (c r : ℝ) (F : X → ℝ),
      let E := fun i => c + r*(u i).val
      SameLimit E F w (m+1) ↔ SameScale E F := by
  obtain ⟨v,g,h,u⟩ := integer_ratios X (m+1)
  refine ⟨v,g,h,fun z c r F => ?_⟩
  exact (reads_polynomial (u _ le_rfl) _ _).trans
    (scale_grid (Nat.succ_pos _) (fun i => (z i).val) (fun i _ => by
      have := (z i).isLt
      omega) F c r)

/-- Even without a grid, one scalar recovers every gap ratio
witnessed by a nonzero three-label relation of height at most m+1. -/
theorem triple_scalar (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X] (m : ℕ) :
    ∃ v : X → ℕ, (∀ i, 0 < v i) ∧
      let w := normalize (fun i => (v i:ℝ))
      Preparation w ∧
      ∀ E F, SameLimit E F w (m+1) →
        (∀ i j, E i = E j ↔ F i = F j) ∧
        ∀ x a b z, OnThree E (m+1) x a b z → x ≠ a → x ≠ b → E a ≠ E b →
          (E x - E a)*(F b - F a) = (F x - F a)*(E b - E a) := by
  obtain ⟨v,g,h,u⟩ := integer_ratios X (m+1)
  refine ⟨v,g,h,fun E F hit => ?_⟩
  have e := (reads_polynomial (u _ le_rfl) E F).mp hit
  exact ⟨fun i j => ⟨pairs_at e (Nat.succ_pos _) i j,pairs_at e.symm (Nat.succ_pos _) i j⟩,
    fun _ _ _ _ => triple_ratio e (Nat.succ_pos _)⟩

/-- All smaller completed orders, with every population, can fail
even against another commensurate table. At the displayed height
one positive integer-ratio population distinguishes the two. -/
theorem grid_sharp (m : ℕ) :
    let E := delayedThreeLevelSpectrum (m+1)
    let F := delayedThreeLevelSpectrum (m+2)
    ¬SameScale E F ∧ (∀ q < m+1, ∀ w, SameLimit E F w q) ∧
      ∃ v : Fin 3 → ℕ, (∀ i, 0 < v i) ∧
        let w := normalize (fun i => (v i:ℝ))
        Preparation w ∧ ¬SameLimit E F w (m+1) := by
  let E := delayedThreeLevelSpectrum (m+1)
  let F := delayedThreeLevelSpectrum (m+2)
  have no : ¬SameScale E F := by
    rintro ⟨c,r,_,e⟩
    have a := e 0
    have b := e 1
    have d := e 2
    change (1:ℝ) = c + r*1 at d
    norm_num [E,F,delayedThreeLevelSpectrum] at a b
    have l : r = 1 := by linarith only [a,d]
    rw [l] at b
    linarith only [a,b]
  refine ⟨no,fun q lo w => ?_,?_⟩
  · have eq : ResolvedReplicaDetects E q = ResolvedReplicaDetects F q := by
      funext z
      exact propext ((resolvedReplicaDetects_delayedThreeLevel_iff_eq_zero_of_lt
        _ q (by omega : 0 < m+1) lo z).trans
        (resolvedReplicaDetects_delayedThreeLevel_iff_eq_zero_of_lt
          _ q (by omega : 0 < m+2) (by omega) z).symm)
    have h : ∀ u, Preparation u → SameLimit E F u q := by
      intro u a
      exact (same_limit_iff _).mpr ((scalar_comparison a.1
        (fun _ r => eq ▸ r)).2.mpr eq)
    exact (same_limit_eval _).mpr (congrArg (MvPolynomial.eval w) (populations_iff.mp h))
  obtain ⟨v,h,p,u⟩ := grid_scalar (Fin 3) m
  let z : Fin 3 → Fin (m+2) := ![⟨0,by omega⟩,⟨m+1,by omega⟩,⟨1,by omega⟩]
  have e : (fun i => (0:ℝ) + 1*(z i).val) = E := by
    funext i
    fin_cases i <;> simp [z,E,delayedThreeLevelSpectrum]
  have hit := u z 0 1 F
  dsimp only at hit
  rw [e] at hit
  exact ⟨v,h,p,fun t => no (hit.mp t)⟩

#print axioms triple_scalar
#print axioms grid_scalar
#print axioms grid_sharp

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
