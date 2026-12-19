import GaloisForLFunctions.HTGeometry.UniformObservations.TensorLines
import GaloisForLFunctions.HTGeometry.UniformObservations.Twist

/-!
# Incidence defined by the scalar maximum

Take projective points entirely in the equality locus. Two points
are incident if every superposition also attains equality. The pair
test alone makes the original alternatives a faithful subset of this
geometry. A response on the larger geometry therefore forces one on
the original set, before choosing any tensor coordinates.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Projective

open Activation

variable {E : Type*} {N : Set (Set E)} {z w : E → ℂ}

def Point (N : Set (Set E)) [Fintype E] :=
  {p : Ray E // ∀ c : ℂ, Peak N (c • p.rep)}

def joins [Fintype E] (p q : Point N) : Prop :=
  ∀ a b : ℂ, Peak N (a • p.val.rep + b • q.val.rep)

def family (N : Set (Set E)) [Fintype E] : Set (Set (Point N)) := independent joins

variable [Fintype E]

theorem maximal (p : Point N) : Peak N p.val.rep := by
  simpa only [one_smul] using p.property 1

theorem touches (p q : Point N) : Touch (family N) p q ↔ joins p q := by
  refine touch_independent (r := joins) ?_ ?_ p q
  · intro x a b
    rw [← add_smul]
    exact x.property _
  · intro x y h a b
    rw [add_comm]
    exact h b a

omit [Fintype E] in
theorem rep_scale (nz : z ≠ 0) :
    ∃ c : ℂ, c • z = (Projectivization.mk ℂ z nz).rep :=
  (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mp (Projectivization.mk ℂ z nz).mk_rep

omit [Fintype E] in
theorem scale_rep (nz : z ≠ 0) :
    ∃ c : ℂ, c • (Projectivization.mk ℂ z nz).rep = z :=
  (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mp (Projectivization.mk ℂ z nz).mk_rep.symm

def point (nz : z ≠ 0) (u : ∀ c : ℂ, Peak N (c • z)) : Point N :=
  ⟨Projectivization.mk ℂ z nz,by
    intro a
    obtain ⟨c,h⟩ := rep_scale nz
    rw [← h,← mul_smul]
    exact u _⟩

/-- The criterion is independent of the two representatives. -/
theorem line_test (nz : z ≠ 0) (nw : w ≠ 0)
    (u : ∀ c : ℂ, Peak N (c • z)) (v : ∀ c : ℂ, Peak N (c • w)) :
    Touch (family N) (point nz u) (point nw v) ↔
      ∀ a b : ℂ, Peak N (a • z + b • w) := by
  rw [touches]
  unfold joins point
  dsimp only
  constructor
  · intro h a b
    obtain ⟨c,g⟩ := scale_rep nz
    obtain ⟨d,k⟩ := scale_rep nw
    simpa only [mul_smul,g,k] using h (a*c) (b*d)
  · intro h a b
    obtain ⟨c,g⟩ := rep_scale nz
    obtain ⟨d,k⟩ := rep_scale nw
    rw [← g,← k,← mul_smul,← mul_smul]
    exact h _ _

omit [Fintype E] in
theorem single_ne (x : E) : indicator {x} ≠ 0 := by
  intro h
  have e := congrFun h x
  simp [indicator] at e

variable (h : Pairs N)

include h in
theorem clique_max (z : E → ℂ)
    (support : ∀ x y, z x ≠ 0 → z y ≠ 0 → Touch N x y) : Peak N z := by
  apply (h.lossless.maximal_iff _).mpr
  have vanishes {x y} (v : ¬Touch N x y) : z x * z y = 0 := by
    by_contra n
    exact v (support _ _ (left_ne_zero_of_mul n) (right_ne_zero_of_mul n))
  intro x y
  by_cases t : Touch N x y
  · rw [signal,Matrix.of_apply,if_pos t]
  obtain ⟨a,b,p⟩ := h.partner t
  rw [(h.reciprocal t p).signal_eq p.1,vanishes p.1,vanishes t]

include h in
theorem edge_max {x y : E} (t : Touch N x y) (a b : ℂ) :
    Peak N (a • indicator {x} + b • indicator {y}) := by
  have ends (z : E) (f : (a • indicator {x} + b • indicator {y}) z ≠ 0) : z = x ∨ z = y := by
    by_contra n
    obtain ⟨u,v⟩ := not_or.mp n
    simp [indicator,u,v] at f
  apply clique_max h
  intro i j p q
  rcases ends i p with rfl|rfl <;> rcases ends j q with rfl|rfl
  · exact .inl rfl
  · exact t
  · exact t.flip
  · exact .inl rfl

include h in
theorem single_peak (x : E) (a : ℂ) : Peak N (a • indicator {x}) := by
  simpa only [zero_smul,add_zero] using edge_max h (x := x) (.inl rfl) a 0

def embed (x : E) : Point N := point (single_ne x) (single_peak h x)

theorem faithful : Faithful N (family N) (embed h) := by
  constructor
  · intro x y e
    have p : Projectivization.mk ℂ _ (single_ne x) = Projectivization.mk ℂ _ (single_ne y) :=
      congrArg Subtype.val e
    obtain ⟨r,u⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mp p
    by_contra n
    have f := congrFun u x
    simp [indicator,n] at f
  · intro x y
    rw [embed,embed,line_test]
    refine ⟨fun t => edge_max h t,fun g => ?_⟩
    by_cases e : x = y
    · exact .inl e
    have eq : (1 : ℂ) • indicator {x} + (1 : ℂ) • indicator {y} = indicator {x,y} := by
      funext i
      by_cases f : i = x
      · subst i
        simp [indicator,e]
      simp [indicator,f]
    apply (h.probe_pair x y).mp
    rw [← eq]
    exact g 1 1

include h in
theorem reflects (r : ∃ m, Binary.Responds (family N) m) :
    ∃ m, Binary.Responds N m := by
  obtain ⟨_,k⟩ := r
  exact (Binary.exists_iff N).mpr
    ⟨h.connected,((faithful h).pull k.roles).noClaw,h.noDiamond,h.squares⟩

#print axioms line_test
#print axioms clique_max
#print axioms faithful
#print axioms reflects

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Projective
