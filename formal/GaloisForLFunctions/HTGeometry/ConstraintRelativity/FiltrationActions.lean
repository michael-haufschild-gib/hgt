import GaloisForLFunctions.HTGeometry.ConstraintRelativity.SiteChains

/-!
# Reading a polynomial action in the geometry of the sites

Local shifts intertwine precisely with the powers needed to read the
coefficients of a polynomial action. In the dual of any law containing
the common shift, the jth level consists exactly of those coefficient
lists whose pure term of order j belongs to the law.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}

namespace Filtration
open Configuration Configuration.Diagram
variable {F : ℕ → Submodule k (ι → k)} {a : ι → k}
  {M : Type*} [AddCommGroup M] [Module k M] {P : ι → Submodule k M} {T : End k M}

abbrev Sites (k ι : Type*) [Field k] (N : ℕ) := ι → Jet k N

def evaluations (k ι : Type*) [Field k] (N : ℕ) :=
  Diagram.coordinates k (ι := ι) (Branch k N)

def basic (A : Subalgebra k (Sites k ι N)) :=
  Configuration.view (evaluations k ι N) A

def spaces (A : Subalgebra k (Sites k ι N)) (i : ι) :=
  LinearMap.range (basic A i)

variable {r : ι → Dual k (Jet k N) →ₗ[k] M}

def Shifts (r : ι → Dual k (Jet k N) →ₗ[k] M) (T : End k M) :=
  Fits (D := Branch k N) r (fun _ => truncatedRoot k N) T

theorem shift_power (ht : Shifts r T) (i : ι) (j : ℕ) (f : Dual k (Jet k N)) :
    (T^j) (r i f) = r i (times (truncatedRoot k N ^ j) f) := by
  induction j with
  | zero => rw [pow_zero,pow_zero,End.one_apply,times_one]
  | succ j ih =>
    rw [pow_succ' T,End.mul_apply,ih,show T _ = _ from ht i _]
    congr 1
    ext a
    rw [times_apply,times_apply,times_apply,pow_succ,mul_assoc]

theorem monomial (ht : Shifts r T) (i : ι) (j : ℕ) (c : k) (f : Dual k (Jet k N)) :
    r i (times (mon N j c) f) = c • (T^j) (r i f) := by
  rw [shift_power ht,← map_smul,variable_power]
  congr 1
  ext a
  have h : mon N j c = c • mon N j (1 : k) := by
    rw [← mon_smul,smul_eq_mul,mul_one]
  rw [times_apply,LinearMap.smul_apply,times_apply,h,smul_mul_assoc,map_smul]

theorem polynomial (ht : Shifts r T) (i : ι) (b : Jet k N) (f : Dual k (Jet k N)) :
    r i (times b f) =
      ∑ j ∈ Finset.range N, row k N j b • (T^j) (r i f) := by
  have he : times b f = ∑ j ∈ Finset.range N, times (mon N j (row k N j b)) f := by
    ext x
    rw [times_apply,LinearMap.sum_apply]
    conv_lhs => rw [← decompose k b,Finset.sum_mul,map_sum]
    rfl
  rw [he,map_sum]
  exact Finset.sum_congr rfl fun j _ => monomial ht i j _ f

theorem at_level (ht : Shifts r T) (a : ι → k) (j : ℕ) :
    a ∈ level T (fun i => LinearMap.range (r i)) j ↔
      ∃ L, Fits (D := Branch k N) r (mono N j a) L := by
  constructor
  · rintro ⟨L,hL⟩
    exact ⟨L,fun i f => (hL i _ ⟨f,rfl⟩).trans (monomial ht i j _ f).symm⟩
  · rintro ⟨L,hL⟩
    refine ⟨L,?_⟩
    rintro i _ ⟨f,rfl⟩
    exact (hL i f).trans (monomial ht i j _ f)

variable {A : Subalgebra k (Sites k ι N)} {x : A}

def dualShift (x : A) := (LinearMap.mul k A x).dualMap

theorem at_site (hx : x.val = fun _ => truncatedRoot k N) :
    Shifts (basic A) (dualShift x) := by
  intro i f
  have he : evaluations k ι N i x.val = truncatedRoot k N := congrFun hx i
  exact (times_view (π := evaluations k ι N) x i f).trans
    (congrArg (fun y => basic A i (times y f)) he)

theorem invariant (hx : x.val = fun _ => truncatedRoot k N) :
    Invariant (dualShift x) (spaces A) := by
  rintro i _ ⟨f,rfl⟩
  exact ⟨_,(at_site hx i f).symm⟩

theorem nilpotent (hx : x.val = fun _ => truncatedRoot k N) : dualShift x ^ N = 0 := by
  have he (n : ℕ) (f : Dual k A) (a : A) : (dualShift x ^ n) f a = f ((x^n)*a) := by
    induction n generalizing a with
    | zero => rw [pow_zero,pow_zero,End.one_apply,one_mul]
    | succ j ih =>
      rw [pow_succ',End.mul_apply]
      change (dualShift x ^ j) f (x*a) = _
      rw [ih,← mul_assoc,pow_succ]
  have hz : x^N = 0 := by
    apply Subtype.ext
    rw [Subalgebra.coe_pow,hx]
    funext i
    exact truncatedRoot_pow_horizon k N
  ext f a
  rw [he,hz,zero_mul,map_zero]
  rfl

theorem long [Fintype ι] {A : Subalgebra k (Sites k ι (N+1))} {x : A}
    (hx : x.val = fun _ => truncatedRoot k (N+1))
    (h : Full (evaluations k ι (N+1)) A) :
    Long (dualShift x) (spaces A) N := by
  intro i
  let f := row k (N+1) N (D := k)
  refine ⟨basic A i f,⟨f,rfl⟩,?_⟩
  rw [shift_power (at_site hx)]
  intro h0
  have hz : times (truncatedRoot k (N+1) ^ N) f = 0 :=
    view_injective h i (h0.trans (map_zero _).symm)
  have he := LinearMap.congr_fun hz 1
  rw [times_apply,mul_one,variable_power] at he
  change row k (N+1) N (mon (N+1) N (1 : k)) = 0 at he
  rw [row_mon k (by omega),if_pos rfl] at he
  exact one_ne_zero he

theorem reads [Fintype ι] (hx : x.val = fun _ => truncatedRoot k N)
    (a : ι → k) (j : ℕ) :
    a ∈ level (dualShift x) (spaces A) j ↔ mono N j a ∈ A := by
  haveI : FiniteDimensional k (Jet k N) := finite_jet k N
  exact (at_level (at_site hx) a j).trans
    (Configuration.reconstruct (π := evaluations k ι N) (A := A)
      (fun _ _ h => funext h) _).symm

theorem recovers [Fintype ι] (h : Valid N F) :
    level (dualShift (control h)) (spaces (splitLaw h)) = F := by
  funext j
  ext a
  exact (reads (x := control h) rfl a j).trans (mono_iff h j a)

end Filtration

end
end HTGeometry.ConstraintRelativity.Detector.Jets
