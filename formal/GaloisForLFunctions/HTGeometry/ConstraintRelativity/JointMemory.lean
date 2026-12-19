import GaloisForLFunctions.HTGeometry.ConstraintRelativity.JointLaw

/-!
# Minimal experiments for a joint law

On compatible inputs the permitted controls are the unary operations and
left and right multiplication by actual responses of the law. A detector
may forget more data than the law. Its minimum state dimension is exactly
the least dimension of a subspace of the law's scalar experiments that is
closed under continuation and still distinguishes the marked input.
The ambient data and the family of controls may be infinite.
-/

namespace HTGeometry.ConstraintRelativity.JointLaw

open Module Continuation
noncomputable section

variable {k V ι α β : Type*} [Field k] [AddCommGroup V] [Module k V]
  {S : System k V ι α β} {A B : Submodule k V} {H : Submodule k (History k V α β)}

/-- Only actual responses of the law are available as multipliers. -/
def control (S : System k V ι α β) (A : Submodule k V) : Letter A α β → End k V
  | .unary a => S.op a
  | .left b x => S.prod b x.val
  | .right b y => (S.prod b).flip y.val

theorem Law.stable (hb : Law S B) (e : A ≤ B) : Stable (control S A) B := by
  intro a x hx
  cases a with
  | unary u => exact hb.unary u x hx
  | left b y => exact hb.binary b _ (e y.property) _ hx
  | right b y => exact hb.binary b _ hx _ (e y.property)

/-- Two independent corrections make stability under the initial law
sufficient for an intermediate subspace to be a law in its own right. -/
theorem law_of_stable (hd : Separate S) (ha : Law S A) (hf : Full S A)
    {i j : ι} (hij : i ≠ j) (e : A ≤ B) (hs : Stable (control S A) B) : Law S B := by
  refine ⟨fun x hx => e (ha.marked x hx), fun a => hs (.unary a), ?_⟩
  intro b x hx y hy
  obtain ⟨u,hu,he⟩ := hf i x
  obtain ⟨v,hv,hg⟩ := hf j y
  have hub : u ∈ B := by simpa only [sub_sub_cancel] using B.sub_mem hx (e he)
  have hp : S.prod b (x-u) y ∈ B := hs (.left b ⟨x-u,he⟩) y hy
  have hq : S.prod b u (y-v) ∈ B := hs (.right b ⟨y-v,hg⟩) u hub
  have m := B.add_mem hp hq
  rw [map_sub (S.prod b), LinearMap.sub_apply, map_sub (S.prod b u),
    hd i j hij b _ hu _ hv, sub_zero, sub_add_cancel] at m
  exact m

/-- Restriction to the initial value identifies the entire space of
experiments with the algebraic dual of the missing responses. -/
def testsDual (hl : Local S) (ha : Law S A) (hp : Squares S A)
    {i : ι} (hc : Covers S A i) : tests S A ≃ₗ[k] Dual k (V ⧸ A) := by
  let f : tests S A →ₗ[k] Dual k V := read.comp (tests S A).subtype
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply tests_faithful hl hc _ ((tests S A).sub_mem x.property y.property)
    exact fun z _ => sub_eq_zero.mpr (LinearMap.congr_fun h z)
  have he : LinearMap.range f = A.dualAnnihilator := by
    rw [show f = read.comp (tests S A).subtype from rfl, LinearMap.range_comp,
      Submodule.range_subtype, tests_read ha hp hc]
  exact ((LinearEquiv.ofInjective f hi).trans (LinearEquiv.ofEq _ _ he)).trans
    A.dualQuotEquivDualAnnihilator.symm

private theorem codim_bound {W : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (p : W →ₗ[k] Dual k V) :
    FiniteDimensional k (V ⧸ (LinearMap.range p).dualCoannihilator) ∧
      finrank k (V ⧸ (LinearMap.range p).dualCoannihilator) ≤ finrank k W := by
  have he : (LinearMap.range p).dualCoannihilator = LinearMap.ker p.flip := by
    ext x
    rw [Submodule.mem_dualCoannihilator, LinearMap.mem_ker]
    constructor
    · exact fun h => LinearMap.ext fun w => h _ ⟨w,rfl⟩
    · rintro h _ ⟨w,rfl⟩
      exact LinearMap.congr_fun h w
  rw [he]
  have e := p.flip.quotKerEquivRange
  refine ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective, ?_⟩
  rw [e.finrank_eq]
  exact (Submodule.finrank_le _).trans_eq Subspace.dual_finrank_eq

/-- The initial values give at most one linear constraint per state. -/
theorem joint_dimension (H : Submodule k (History k V α β)) [FiniteDimensional k H] :
    FiniteDimensional k (V ⧸ joint H) ∧ finrank k (V ⧸ joint H) ≤ finrank k H := by
  have e := codim_bound (k := k) (W := H) (V := V)
    ((read (k := k) (V := V) (α := α) (β := β)).comp H.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype] at e
  exact e

/-- Every invariant subspace of experiments yields a detector of no
larger dimension. Conversely every detector yields that many experiments. -/
theorem memory (hl : Local S) (hd : Separate S) (ha : Law S A) (hf : Full S A)
    {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (x : V) (n : ℕ) :
    retains (control S A) A x n ↔
      ∃ H ≤ tests S A, Stable after H ∧ (∃ f ∈ H, f [] x ≠ 0) ∧
        FiniteDimensional k H ∧ finrank k H ≤ n := by
  constructor
  · rintro ⟨B, e, hs, hx, hfin, hn⟩
    have hb := law_of_stable hd ha hf hij e hs
    have hfull : Full S B := by
      intro p y
      obtain ⟨z,hz,hy⟩ := hf p y
      exact ⟨z,hz,e hy⟩
    have hp := hd.squares hb hfull hij hil hjl
    let E := testsDual hl hb hp (hfull i)
    refine ⟨tests S B, tests_anti S e, tests_stable S B, ?_, E.symm.finiteDimensional, ?_⟩
    · have ht : x ∉ joint (tests S B) := by rw [recover hb hp (hfull i)]; exact hx
      rw [mem_joint] at ht
      push Not at ht
      exact ht
    · rw [E.finrank_eq, Subspace.dual_finrank_eq]
      exact hn
  · rintro ⟨U, he, hs, ⟨f,hf,hx⟩, hfin, hn⟩
    have h := he.trans (tests_le S A)
    have e := (tests_iff h hs).mp he
    obtain ⟨hfd, hb⟩ := joint_dimension U
    exact ⟨joint U, e, (joint_law h hs).stable e, fun hm => hx (mem_joint.mp hm f hf),
      hfd, hb.trans hn⟩

/-- Every omitted site alone carries a faithful copy of the same response
space. The action on that copy is inherited from the original operations. -/
def observe (S : System k V ι α β) (H : Submodule k (History k V α β)) (i : ι) :
    H →ₗ[k] Dual k (S.omitted i) where
  toFun f := (f.val []).comp (S.omitted i).subtype
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem observe_injective (hl : Local S) {i : ι} (hc : Covers S A i)
    (he : H ≤ tests S A) : Function.Injective (observe S H i) := by
  intro f g h
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply tests_faithful hl hc _ (he (H.sub_mem f.property g.property))
  exact fun z hz => sub_eq_zero.mpr (LinearMap.congr_fun h ⟨z,hz⟩)

theorem observe_word (hl : Local S) (he : H ≤ experiments S) (hs : Stable after H)
    (i : ι) (w : List (Letter V α β)) (f : H) (z : S.omitted i) :
    observe S H i ⟨after w f.val, hs w _ f.property⟩ z =
      f.val [] (act (operate S) w z.val) :=
  (show Equations S f.val from he f.property).word hl w i z.val z.property

theorem dimension_bound (hl : Local S) {i : ι} (hc : Covers S A i)
    [FiniteDimensional k (S.omitted i)] (he : H ≤ tests S A) :
    FiniteDimensional k H ∧ finrank k H ≤ finrank k (S.omitted i) := by
  have hi := observe_injective hl hc he
  exact ⟨FiniteDimensional.of_injective _ hi,
    (LinearMap.finrank_le_finrank_of_injective hi).trans_eq Subspace.dual_finrank_eq⟩

end
end HTGeometry.ConstraintRelativity.JointLaw
