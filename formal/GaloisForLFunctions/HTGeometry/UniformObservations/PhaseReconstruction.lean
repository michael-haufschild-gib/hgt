import GaloisForLFunctions.HTGeometry.UniformObservations.AnalyticIncidence

/-!
# Reconstructing the product without fixing its degree

The two-blocker condition gives a unique analytic response with an
additive probe and a common phase. Absence of a claw is exactly what
makes its polarization Jordan. Conversely even one response satisfying
the fundamental identity forces both combinatorial conditions.
-/

open Finset Complex Matrix
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Phase

open Quadratic Activation

variable {E : Type*} [Fintype E] {N : Set (Set E)} {q : (E → ℂ) → (E → ℂ) → E → ℂ}

theorem analytic (p : Pairs N) (y : E → ℂ) :
    AnalyticOnNhd ℂ (fun x => Q N x y) Set.univ := by
  have proj (a : E) : AnalyticOnNhd ℂ (fun x : E → ℂ => x a) Set.univ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : E => ℂ) a).analyticOnNhd _
  have k (a b : E) : AnalyticOnNhd ℂ (fun x => signal N x a b) Set.univ := by
    have e : (fun x => signal N x a b) =
        fun x : E → ℂ => x (p.perm (a,b)).1 * x (p.perm (a,b)).2 :=
      funext fun x => p.signal_perm x (a,b)
    rw [e]
    exact (proj _).mul (proj _)
  exact AnalyticOnNhd.pi (f := fun i x => Q N x y i) fun i =>
    univ.analyticOnNhd_fun_sum (f := fun j x => signal N x i j * conj (y j))
      fun j _ => (k i j).mul analyticOnNhd_const

theorem induced (p : Pairs N) : Fits N (Q N) := by
  refine ⟨⟨analytic p,add_second N,?_⟩,?_⟩
  · intro u b x y
    have r (i j : E) : signal N (u • x) i j = u^2 * signal N x i j := by
      rw [p.signal_perm (u • x) (i,j),p.signal_perm x (i,j)]
      simp only [Pi.smul_apply,smul_eq_mul,pow_two,mul_mul_mul_comm u _ u]
    have e : Q N (u • x) y = u^2 • Q N x y := by
      funext i
      simp only [Q,r,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    rw [scale_second,e,smul_smul,pow_two,← mul_assoc,mul_comm (conj u),unit_mul b,one_mul]
  intro S i j
  rw [column,signal_mask]
  rfl

theorem Fits.determined (f : Fits N q) (p : Pairs N) : q = Q N := by
  have g := induced p
  have s := f.silent_of_pairs p
  have t := g.silent_of_pairs p
  rw [← f.1.diagonal s,(f.triple s).unique (g.triple t),g.1.diagonal t]

theorem unique (b : TwoBlockers N) : ∃! q, Fits N q := by
  have p := (blockers_iff _).mp b
  exact ⟨_,induced p,fun _ f => f.determined p⟩

theorem Fits.jordan_iff (f : Fits N q) (b : TwoBlockers N) :
    Jordan (polarize q) ↔ NoClaw N := by
  have p := (blockers_iff _).mp b
  constructor
  · intro j
    have h := j.fundamental
    rw [f.1.diagonal (f.silent_of_pairs p)] at h
    exact p.noClaw (f.rigidity h).2.2
  exact fun c => ((exclusion_iff _).mp ⟨b,c⟩).2 _ (f.triple (f.silent_of_pairs p))

/-- No algebra law is supplied on the left. On the right even existence
is part of the conclusion, and uniqueness holds before imposing the identity. -/
theorem reconstruction (N : Set (Set E)) :
    TwoBlockers N ∧ NoClaw N ↔ (∃! q, Fits N q) ∧ ∀ q, Fits N q → Fundamental q := by
  constructor
  · rintro ⟨b,c⟩
    refine ⟨unique b,fun q f => ?_⟩
    have h := ((f.jordan_iff b).mpr c).fundamental
    rwa [f.1.diagonal (f.silent_of_pairs ((blockers_iff N).mp b))] at h
  rintro ⟨⟨q,f,_⟩,h⟩
  obtain ⟨_,p,t⟩ := f.rigidity (h q f)
  exact ⟨(blockers_iff _).mpr p,p.noClaw t⟩

theorem existence_iff (N : Set (Set E)) :
    (∃ q, Fits N q ∧ Fundamental q) ↔ TwoBlockers N ∧ NoClaw N := by
  constructor
  · rintro ⟨q,f,h⟩
    obtain ⟨_,p,t⟩ := f.rigidity h
    exact ⟨(blockers_iff _).mpr p,p.noClaw t⟩
  intro v
  obtain ⟨⟨q,f,_⟩,t⟩ := (reconstruction _).mp v
  exact ⟨q,f,t q f⟩

/-- The factors in this formula are quotients of the original set. -/
theorem Fits.matrix (f : Fits N q) {m : E → E → E} (h : Binary.Responds N m) (x y : E → ℂ) :
    h.matrix (q x y) = h.matrix x * (h.matrix y)ᴴ * h.matrix x := by
  rw [f.determined h.pairs,representation h]

theorem Fits.product (f : Fits N q) {m : E → E → E} (h : Binary.Responds N m) (x y z : E → ℂ) :
    h.matrix (polarize q x y z) = standardProduct (h.matrix x) (h.matrix y) (h.matrix z) := by
  rw [f.determined h.pairs]
  exact standard_map h x y z

/-- Starting with an exclusion table, the two tests give the whole
representation. In particular no chart or operation is an input. -/
theorem classification (N : Set (Set E)) :
    TwoBlockers N ∧ NoClaw N ↔ (∃! q, Fits N q) ∧
      ∃ m, ∃ h : Binary.Responds N m, ∀ q, Fits N q →
        Jordan (polarize q) ∧ ∀ x y, h.matrix (q x y) = h.matrix x * (h.matrix y)ᴴ * h.matrix x := by
  constructor
  · rintro ⟨b,c⟩
    have p := (blockers_iff _).mp b
    obtain ⟨m,h⟩ := (Binary.exists_iff _).mpr ⟨p.connected,c,p.noDiamond,p.squares⟩
    exact ⟨unique b,m,h,fun _ f => ⟨(f.jordan_iff b).mpr c,f.matrix h⟩⟩
  rintro ⟨_,m,h,_⟩
  exact ⟨(blockers_iff _).mpr h.pairs,h.roles.noClaw⟩

#print axioms analytic
#print axioms induced
#print axioms Fits.determined
#print axioms unique
#print axioms Fits.jordan_iff
#print axioms reconstruction
#print axioms existence_iff
#print axioms Fits.matrix
#print axioms Fits.product
#print axioms classification

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Phase
