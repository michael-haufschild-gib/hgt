import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ContinuationRank

/-!
# The price of extending a detector beyond its promised inputs

The promised inputs arrive by f : X → V. A prescribed quotient q : X → Y
carries operations S compatible with the operations T on V. Extend q to
an arbitrary linear readout r on V. Record the errors r Tᵢ − Sᵢ r after
every continuation. They vanish on the promised inputs.

The exact dimension needed on V is dim Y plus the minimum rank of this
single matrix of errors over all choices of r. Its kernel is the largest
invariant space on which the readout is equivariant. The result holds
without finiteness of the input spaces or of the family of operations.
-/

namespace HTGeometry.ConstraintRelativity.Continuation
open Module
noncomputable section

variable {k V X Y ι : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- The graph of the promised experiment is preserved by the operations. -/
def Compatible (T : ι → End k V) (f : X →ₗ[k] V) (S : ι → End k Y) (q : X →ₗ[k] Y) :=
  ∀ i x, ∃ y, T i (f x) = f y ∧ q y = S i (q x)

/-- On the promised inputs the quotient makes exactly the identifications of q. -/
def realizes (T : ι → End k V) (f : X →ₗ[k] V) (q : X →ₗ[k] Y) (n : ℕ) : Prop :=
  ∃ N : Submodule k V, Stable T N ∧ (∀ x, f x ∈ N ↔ q x = 0) ∧
    FiniteDimensional k (V ⧸ N) ∧ finrank k (V ⧸ N) ≤ n

/-- All failures of commutation, with the continuation applied first. -/
def errors (T : ι → End k V) (S : ι → End k Y) (r : V →ₗ[k] Y) :
    V →ₗ[k] (List ι → ι → Y) :=
  LinearMap.pi fun w => LinearMap.pi fun i => (r.comp (T i) - (S i).comp r).comp (act T w)

variable {T : ι → End k V} {f : X →ₗ[k] V} {S : ι → End k Y} {q : X →ₗ[k] Y}
  {r : V →ₗ[k] Y} {N : Submodule k V}

theorem errors_apply (T : ι → End k V) (S : ι → End k Y) (r : V →ₗ[k] Y)
    (v : V) (w : List ι) (i : ι) :
    errors T S r v w i = r (T i (act T w v)) - S i (r (act T w v)) := rfl

theorem errors_stable (T : ι → End k V) (S : ι → End k Y) (r : V →ₗ[k] Y) :
    Stable T (LinearMap.ker (errors T S r)) := by
  intro i x hx
  rw [LinearMap.mem_ker] at hx ⊢
  funext w
  exact congrFun hx (i :: w)

/-- Largest invariant subspace on which the readout commutes. -/
theorem errors_maximal (hs : Stable T N) :
    N ≤ LinearMap.ker (errors T S r) ↔ ∀ i, ∀ x ∈ N, r (T i x) = S i (r x) := by
  constructor
  · intro h i x hx
    exact sub_eq_zero.mp (congrFun (congrFun (LinearMap.mem_ker.mp (h hx)) []) i)
  · intro h x hx
    rw [LinearMap.mem_ker]
    funext w i
    rw [errors_apply]
    apply sub_eq_zero.mpr
    apply h
    induction w generalizing x with
    | nil => exact hx
    | cons j w ih => exact ih (hs j x hx)

theorem errors_zero (hc : Compatible T f S q) (he : ∀ x, r (f x) = q x) (x : X) :
    errors T S r (f x) = 0 := by
  funext w i
  induction w generalizing x with
  | nil =>
    obtain ⟨y,h,g⟩ := hc i x
    change r (T i (f x)) - S i (r (f x)) = 0
    rw [h,he,he,g,sub_self]
  | cons j w ih =>
    obtain ⟨y,h,_⟩ := hc j x
    change errors T S r (T j (f x)) w i = 0
    rw [h]
    exact ih y

/-- Pair an extended readout with all its continued errors. -/
def enlarged (T : ι → End k V) (S : ι → End k Y) (r : V →ₗ[k] Y) :
    V →ₗ[k] Y × LinearMap.range (errors T S r) :=
  r.prod (errors T S r).rangeRestrict

theorem enlarged_zero (v : V) : enlarged T S r v = 0 ↔ r v = 0 ∧ errors T S r v = 0 := by
  change (r v, (errors T S r).rangeRestrict v) = ((0 : Y),0) ↔ _
  rw [Prod.mk.injEq, Subtype.ext_iff]
  rfl

theorem enlarged_stable (T : ι → End k V) (S : ι → End k Y) (r : V →ₗ[k] Y) :
    Stable T (LinearMap.ker (enlarged T S r)) := by
  intro i x hx
  rw [LinearMap.mem_ker, enlarged_zero] at hx ⊢
  have h := (errors_maximal (errors_stable T S r)).mp (le_refl _) i x
    (LinearMap.mem_ker.mpr hx.2)
  rw [h,hx.1,map_zero]
  exact ⟨rfl,LinearMap.mem_ker.mp (errors_stable T S r i x (LinearMap.mem_ker.mpr hx.2))⟩

/-- The two contributions to dimension are independent because one can
correct any readout using promised inputs without changing any error. -/
theorem enlarged_surjective (hc : Compatible T f S q) (hq : Function.Surjective q)
    (he : ∀ x, r (f x) = q x) : Function.Surjective (enlarged T S r) := by
  rintro ⟨y,z,hz⟩
  obtain ⟨v,rfl⟩ := hz
  obtain ⟨x,hx⟩ := hq (y - r v)
  refine ⟨f x + v, Prod.ext ?_ (Subtype.ext ?_)⟩
  · change r (f x + v) = y
    rw [map_add, he, hx, sub_add_cancel]
  · change errors T S r (f x + v) = _
    rw [map_add,errors_zero hc he,zero_add]

/-- Any detector on V with the required restriction admits a linear
readout extending q that annihilates the whole detector kernel. -/
theorem extend_readout (e : ∀ x, f x ∈ N → q x = 0) :
    ∃ r : V →ₗ[k] Y, (∀ x, r (f x) = q x) ∧ N ≤ LinearMap.ker r := by
  let g := N.mkQ.comp f
  have hg : LinearMap.ker g ≤ LinearMap.ker q := by
    intro x hx
    exact LinearMap.mem_ker.mpr (e x ((Submodule.Quotient.mk_eq_zero N).mp
      (LinearMap.mem_ker.mp hx)))
  let h := ((LinearMap.ker g).liftQ q hg).comp g.quotKerEquivRange.symm.toLinearMap
  obtain ⟨s,hs⟩ := h.exists_extend
  refine ⟨s.comp N.mkQ,fun x => ?_,(N.ker_mkQ.symm.le.trans (LinearMap.ker_le_ker_comp _ _))⟩
  have he := LinearMap.congr_fun hs (g.rangeRestrict x)
  change s (g x) = (LinearMap.ker g).liftQ q hg
    (g.quotKerEquivRange.symm ⟨g x,_⟩) at he
  rw [LinearMap.quotKerEquivRange_symm_apply_image] at he
  exact he

theorem enlarged_maximal (hs : Stable T N) (hr : N ≤ LinearMap.ker r) (S : ι → End k Y) :
    N ≤ LinearMap.ker (enlarged T S r) := by
  have h : N ≤ LinearMap.ker (errors T S r) := by
    apply (errors_maximal hs).mpr
    intro i x hx
    rw [LinearMap.mem_ker.mp (hr (hs i _ hx)),LinearMap.mem_ker.mp (hr hx),map_zero]
  intro x hx
  rw [LinearMap.mem_ker,enlarged_zero]
  exact ⟨LinearMap.mem_ker.mp (hr hx),LinearMap.mem_ker.mp (h hx)⟩

/-- The price of extending a fixed quotient is exactly the minimum rank
of the continued commutation errors, in addition to its own dimension. -/
theorem extension (hc : Compatible T f S q) (hq : Function.Surjective q) (n : ℕ) :
    realizes T f q n ↔ ∃ r : V →ₗ[k] Y, (∀ x, r (f x) = q x) ∧
      FiniteDimensional k Y ∧ FiniteDimensional k (LinearMap.range (errors T S r)) ∧
      finrank k Y + finrank k (LinearMap.range (errors T S r)) ≤ n := by
  constructor
  · rintro ⟨N,hs,e,hfin,hn⟩
    obtain ⟨r,he,hr⟩ := extend_readout (fun x => (e x).mp)
    have h := enlarged_maximal hs hr S
    let p := N.liftQ _ h
    have hp : Function.Surjective p := by
      intro z
      obtain ⟨v,rfl⟩ := enlarged_surjective hc hq he z
      exact ⟨N.mkQ v,rfl⟩
    haveI := Module.Finite.of_surjective p hp
    haveI : Module.Finite k Y := Module.Finite.of_surjective
      (LinearMap.fst k Y (LinearMap.range (errors T S r))) LinearMap.fst_surjective
    haveI : Module.Finite k (LinearMap.range (errors T S r)) := Module.Finite.of_surjective
      (LinearMap.snd k Y (LinearMap.range (errors T S r))) LinearMap.snd_surjective
    refine ⟨r,he,inferInstance,inferInstance,?_⟩
    rw [← finrank_prod]
    exact (LinearMap.finrank_le_finrank_of_surjective hp).trans hn
  · rintro ⟨r,he,hfy,hfe,hn⟩
    let E := (enlarged T S r).quotKerEquivOfSurjective (enlarged_surjective hc hq he)
    refine ⟨_,enlarged_stable T S r,fun x => ?_,E.symm.finiteDimensional,?_⟩
    · simp only [LinearMap.mem_ker,enlarged_zero,errors_zero hc he,he,and_true]
    · rwa [E.finrank_eq,finrank_prod]

/-- An extension adds no states exactly when a commuting readout exists. -/
theorem free_extension [FiniteDimensional k Y] (hc : Compatible T f S q)
    (hq : Function.Surjective q) :
    realizes T f q (finrank k Y) ↔
      ∃ r : V →ₗ[k] Y, (∀ x, r (f x) = q x) ∧ ∀ i v, r (T i v) = S i (r v) := by
  rw [extension hc hq]
  constructor
  · rintro ⟨r,he,_,hfin,hn⟩
    have h : finrank k (LinearMap.range (errors T S r)) = 0 := by omega
    have hz := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)
    refine ⟨r,he,fun i v => sub_eq_zero.mp ?_⟩
    change errors T S r v [] i = 0
    rw [hz]
    rfl
  · rintro ⟨r,he,h⟩
    have hz : errors T S r = 0 := by
      apply LinearMap.ext
      intro x
      funext w i
      rw [errors_apply,h,sub_self]
      rfl
    refine ⟨r,he,inferInstance,?_⟩
    rw [LinearMap.range_eq_bot.mpr hz]
    exact ⟨inferInstance,by simp⟩

/-- The action on a quotient with stable kernel. -/
def induced (U : ι → End k X) (Q : Submodule k X) (h : Stable U Q) (i : ι) :
    End k (X ⧸ Q) := Q.mapQ Q (U i) (h i)

theorem compatible_quotient {U : ι → End k X}
    (h : ∀ i x, T i (f x) = f (U i x)) {Q : Submodule k X} (hs : Stable U Q) :
    Compatible T f (induced U Q hs) Q.mkQ :=
  fun i x => ⟨U i x,h i x,rfl⟩

/-- A detector restricts to a detector on the promised space. Conversely
every exact realization of such a detector distinguishes the datum. -/
theorem restrict_iff {U : ι → End k X} (h : ∀ i x, T i (f x) = f (U i x))
    (A : Submodule k X) (x : X) (n : ℕ) :
    retains T (A.map f) (f x) n ↔
      ∃ Q : Submodule k X, A ≤ Q ∧ x ∉ Q ∧ Stable U Q ∧ realizes T f Q.mkQ n := by
  constructor
  · rintro ⟨N,ha,hs,hx,hfin,hn⟩
    refine ⟨N.comap f,Submodule.map_le_iff_le_comap.mp ha,hx,?_,N,hs,?_,hfin,hn⟩
    · intro i y hy
      rw [Submodule.mem_comap,← h]
      exact hs i _ hy
    · intro y
      exact (Submodule.Quotient.mk_eq_zero (N.comap f) (x := y)).symm
  · rintro ⟨Q,ha,hx,_,N,hs,he,hfin,hn⟩
    refine ⟨N,?_,hs,fun e => hx ((Submodule.Quotient.mk_eq_zero _).mp ((he x).mp e)),hfin,hn⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (he y).mpr ((Submodule.Quotient.mk_eq_zero _).mpr (ha hy))

/-- Minimize over the promised detector as well as the readout extending it.
An optimal unrestricted detector need not start from the smallest quotient
on promised inputs. -/
theorem extension_cost {U : ι → End k X} (h : ∀ i x, T i (f x) = f (U i x))
    (A : Submodule k X) (x : X) (n : ℕ) :
    retains T (A.map f) (f x) n ↔
      ∃ Q : Submodule k X, A ≤ Q ∧ x ∉ Q ∧ ∃ hs : Stable U Q,
        ∃ r : V →ₗ[k] X ⧸ Q, (∀ y, r (f y) = Q.mkQ y) ∧
        FiniteDimensional k (X ⧸ Q) ∧
        FiniteDimensional k (LinearMap.range (errors T (induced U Q hs) r)) ∧
        finrank k (X ⧸ Q) + finrank k (LinearMap.range (errors T (induced U Q hs) r)) ≤ n := by
  rw [restrict_iff h]
  constructor
  · rintro ⟨Q,ha,hx,hs,hr⟩
    exact ⟨Q,ha,hx,hs,(extension (compatible_quotient h hs) Q.mkQ_surjective n).mp hr⟩
  · rintro ⟨Q,ha,hx,hs,hr⟩
    exact ⟨Q,ha,hx,hs,(extension (compatible_quotient h hs) Q.mkQ_surjective n).mpr hr⟩

/-- If no invariant subspace can avoid the promised inputs, then every
linear extension has exactly the same kernel of continued errors. -/
theorem errors_essential (hc : Compatible T f S q) (hq : Function.Surjective q)
    (hi : Function.Injective q) (he : ∀ x, r (f x) = q x)
    (ha : ∀ P : Submodule k V, Stable T P → (∀ x, f x ∈ P → f x = 0) → P = ⊥) :
    LinearMap.ker (errors T S r) = LinearMap.range f := by
  have hz : LinearMap.ker (enlarged T S r) = ⊥ := by
    apply ha _ (enlarged_stable T S r)
    intro x h
    rw [LinearMap.mem_ker,enlarged_zero,he] at h
    rw [hi (h.1.trans (map_zero q).symm),map_zero]
  apply le_antisymm
  · intro v hv
    obtain ⟨x,hx⟩ := hq (r v)
    have h : f x - v ∈ LinearMap.ker (enlarged T S r) := by
      rw [LinearMap.mem_ker,enlarged_zero,map_sub,map_sub,he,hx,errors_zero hc he,
        LinearMap.mem_ker.mp hv,sub_self,sub_self]
      exact ⟨rfl,rfl⟩
    rw [hz,Submodule.mem_bot,sub_eq_zero] at h
    exact ⟨x,h⟩
  · rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (errors_zero hc he x)

end
end HTGeometry.ConstraintRelativity.Continuation
