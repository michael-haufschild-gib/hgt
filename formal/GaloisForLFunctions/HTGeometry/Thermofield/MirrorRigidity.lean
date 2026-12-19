import GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit

/-!
# Rigidity of the simultaneous thermal limit

In the space of possible simultaneous limits of one operator, take any linear
subspace stable under the componentwise product. If its projection to each
individual channel is full, it is the entire space. No common choice of
diagonal projectors inside the subspace is assumed.

A pair of lifted diagonal matrix units kills an unwanted channel. A second
pair cuts the desired channel back to one entry. Every lift has the correct
diagonal in all channels. Repeating this operation lets us extend a partial
choice to one more channel at a time.
-/

namespace GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit

open scoped Matrix
noncomputable section

variable {ι κ : Type*} {r : κ → ι → ℕ} {d : ι → ι → ℕ}

abbrev Mat (ι : Type*) := Matrix ι ι ℂ

/-- Reading the normalized matrix in a single channel at zero. -/
def view (r : κ → ι → ℕ) (d : ι → ι → ℕ) (q : Option κ) : Mat ι →ₗ[ℂ] Mat ι where
  toFun X := chart r d 0 X q
  map_add' _ _ := Matrix.ext fun _ _ => mul_add _ _ _
  map_smul' _ _ := Matrix.ext fun _ _ => mul_left_comm _ _ _

theorem seen {q : Option κ} {i j : ι} (hw : weight r d q i j = 0) (X : Mat ι) :
    view r d q X i j = X i j := by
  change ((0 : ℝ) : ℂ)^weight r d q i j * X i j = X i j
  rw [hw,pow_zero,one_mul]

theorem unseen {q : Option κ} {i j : ι} (hw : weight r d q i j ≠ 0) (X : Mat ι) :
    view r d q X i j = 0 := by
  change ((0 : ℝ) : ℂ)^weight r d q i j * X i j = 0
  rw [Complex.ofReal_zero,zero_pow hw,zero_mul]

theorem Presents.diagonal (h : Presents r d) (q : Option κ) (i : ι) (X : Mat ι) :
    view r d q X i i = X i i :=
  seen (by cases q <;> simp [weight,h.directed.1]) X

variable [DecidableEq ι]

private theorem view_single (q : Option κ) (i j : ι) (a : ℂ) :
    view r d q (Matrix.single i j a) =
      if weight r d q i j = 0 then Matrix.single i j a else 0 := by
  apply Matrix.ext
  intro k l
  by_cases he : i = k ∧ j = l
  · obtain ⟨rfl,rfl⟩ := he
    split
    · exact seen (by assumption) _
    · exact unseen (by assumption) _
  · change ((0 : ℝ) : ℂ)^weight r d q k l * Matrix.single i j a k l = _
    split <;> simp only [Matrix.single_apply, he, if_false, mul_zero,Matrix.zero_apply]

private theorem view_unit (h : Presents r d) (q : Option κ) (i : ι) :
    view r d q (Matrix.single i i 1) = Matrix.single i i 1 := by
  rw [view_single, if_pos (by cases q <;> simp [weight,h.directed.1])]

variable [Fintype ι]

private theorem keeps (L R : Mat ι) (i j : ι) (a : ℂ) (hl : L i i = 1) (hr : R j j = 1) :
    (L * Matrix.single i j a * R) i j = a := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [Matrix.mul_single_apply_same,hl,hr,one_mul,mul_one]
  · intro k _ hk
    simp [Matrix.mul_apply, Ne.symm hk]

omit [DecidableEq ι] in
theorem Presents.view_mul (h : Presents r d) (q : Option κ) (X Y : Mat ι) :
    view r d q (compose d 0 X Y) = view r d q X * view r d q Y :=
  h.chart_mul 0 X Y q

variable {A : Submodule ℂ (Mat ι)}
  (h : Presents r d)
  (mul : ∀ X ∈ A, ∀ Y ∈ A, compose d 0 X Y ∈ A)
  (onto : ∀ q X, ∃ Y ∈ A, view r d q Y = view r d q X)

omit [Fintype ι] in
include h onto in
private theorem lift_unit (q : Option κ) (i : ι) :
    ∃ U ∈ A, view r d q U = Matrix.single i i 1 ∧ U i i = 1 := by
  obtain ⟨U, hu, he⟩ := onto q (Matrix.single i i 1)
  rw [view_unit h] at he
  exact ⟨U,hu,he, by rw [← h.diagonal q i U,he,Matrix.single_apply_same]⟩

include h mul onto in
private theorem isolate (p : Option κ) (i j : ι) (a : ℂ) (hp : weight r d p i j = 0)
    (s : Finset (Option κ)) (hs : ∀ q ∈ s, weight r d q i j ≠ 0) :
    ∃ Z ∈ A, view r d p Z = Matrix.single i j a ∧ ∀ q ∈ s, view r d q Z = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨Z,hz,e⟩ := onto p (Matrix.single i j a)
    rw [view_single,if_pos hp] at e
    exact ⟨Z,hz,e,by simp⟩
  | @insert q s _ ih =>
    obtain ⟨X,hx,ep,es⟩ := ih (fun u hu => hs u (Finset.mem_insert_of_mem hu))
    obtain ⟨L,hl,el,dl⟩ := lift_unit h onto q i
    obtain ⟨R,hr,er,dr⟩ := lift_unit h onto q j
    let Z := compose d 0 (compose d 0 L X) R
    have hz : Z ∈ A := mul _ (mul _ hl _ hx) _ hr
    have eq : view r d q Z = 0 := by
      unfold Z
      rw [h.view_mul,h.view_mul,el,er,Matrix.single_mul_mul_single,
        unseen (hs q (Finset.mem_insert_self _ _)),mul_zero,zero_mul,Matrix.single_zero]
    have ez : view r d p Z i j = a := by
      unfold Z
      rw [h.view_mul,h.view_mul,ep]
      exact keeps _ _ i j a ((h.diagonal p i L).trans dl) ((h.diagonal p j R).trans dr)
    obtain ⟨U,hu,eu,_⟩ := lift_unit h onto p i
    obtain ⟨V,hv,ev,_⟩ := lift_unit h onto p j
    refine ⟨_,mul _ (mul _ hu _ hz) _ hv,?_,?_⟩
    · rw [h.view_mul,h.view_mul,eu,ev,Matrix.single_mul_mul_single,ez,one_mul,mul_one]
    · intro u he
      rw [h.view_mul,h.view_mul]
      rcases Finset.mem_insert.mp he with rfl | hu'
      · rw [eq,mul_zero,zero_mul]
      · unfold Z
        rw [h.view_mul,h.view_mul,es u hu',mul_zero,zero_mul,mul_zero,zero_mul]

include h mul onto in
private theorem correction (p : Option κ) (s : Finset (Option κ)) (X : Mat ι)
    (hx : ∀ q ∈ s, view r d q X = 0) :
    ∃ Z ∈ A, view r d p Z = view r d p X ∧ ∀ q ∈ s, view r d q Z = 0 := by
  have aux (i j : ι) : ∃ Z ∈ A,
      view r d p Z = view r d p (Matrix.single i j (X i j)) ∧
      ∀ q ∈ s, view r d q Z = 0 := by
    by_cases he : X i j = 0
    · exact ⟨0,A.zero_mem, by rw [he,Matrix.single_zero],fun _ _ => map_zero _⟩
    rw [view_single]
    split
    next hp =>
      apply isolate h mul onto p i j (X i j) hp s
      intro q hq hw
      exact he (by rw [← seen hw X,hx q hq,Matrix.zero_apply])
    next => exact ⟨0,A.zero_mem,map_zero _,fun _ _ => map_zero _⟩
  choose Y hy he hz using aux
  refine ⟨∑ i, ∑ j, Y i j, A.sum_mem fun i _ => A.sum_mem fun j _ => hy i j, ?_, ?_⟩
  · conv => rhs; rw [Matrix.matrix_eq_sum_single X]
    simp only [map_sum,he]
  · intro q hq
    simp only [map_sum,fun i j => hz i j q hq, Finset.sum_const_zero]

include h mul onto in
theorem Presents.match_finite (s : Finset (Option κ)) (X : Mat ι) :
    ∃ Z ∈ A, ∀ q ∈ s, view r d q Z = view r d q X := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,A.zero_mem,by simp⟩
  | @insert p s _ ih =>
    obtain ⟨Y,hy,he⟩ := ih
    obtain ⟨Z,hz,ep,es⟩ := correction h mul onto p s (X-Y)
      (fun q hq => by rw [map_sub,he q hq,sub_self])
    refine ⟨Z+Y,A.add_mem hz hy,fun q hq => ?_⟩
    rw [map_add]
    rcases Finset.mem_insert.mp hq with rfl | hu
    · rw [ep,map_sub,sub_add_cancel]
    · rw [es q hu,zero_add,he q hu]

omit [DecidableEq ι] in
include h mul onto in
/-- Fullness on each individual channel forces fullness of the entire
subalgebra of normalized matrices, for any number of spectra. -/
theorem Presents.rigidity : A = ⊤ := by
  classical
  apply Submodule.eq_top_iff'.mpr
  intro X
  choose q hq using h.visible
  let s := (Finset.univ : Finset (ι × ι)).image fun z => q z.1 z.2
  obtain ⟨Z,hz,he⟩ := h.match_finite mul onto s X
  have eq : X = Z := by
    apply Matrix.ext
    intro i j
    have hp : q i j ∈ s := Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _,rfl⟩
    rw [← seen (hq i j) Z,he _ hp,seen (hq i j) X]
  exact eq.symm ▸ hz

variable [Nonempty ι]

omit [DecidableEq ι] in
/-- Any family closed under linear combinations and componentwise products
that can reproduce each thermal channel separately contains every common limit.
The elements used to match the individual channels must themselves be common
limits. No diagonal operators need to be distinguished in advance. -/
theorem Presents.joint_of_each (h : Presents r d)
    (B : Submodule ℂ (Option κ → Mat ι))
    (closed : ∀ P ∈ B, ∀ Q ∈ B, P * Q ∈ B)
    (each : ∀ q P, (∃ X, HasLimit r X P) →
      ∃ Q ∈ B, (∃ Y, HasLimit r Y Q) ∧ Q q = P q)
    (P : Option κ → Mat ι) (hp : ∃ X, HasLimit r X P) : P ∈ B := by
  let A := B.comap (LinearMap.pi (view r d))
  have eq : A = ⊤ := by
    apply h.rigidity
    · intro X hx Y hy
      have e : chart r d 0 (compose d 0 X Y) = chart r d 0 X * chart r d 0 Y :=
        funext fun q => h.chart_mul 0 X Y q
      change chart r d 0 (compose d 0 X Y) ∈ B
      rw [e]
      exact closed _ hx _ hy
    · intro q X
      obtain ⟨Q,hq,he,eu⟩ := each q (chart r d 0 X)
        ((h.fibre _).mpr ⟨X,rfl, fun Y hy => h.injective 0 hy.symm⟩)
      obtain ⟨Y,rfl,_⟩ := (h.fibre _).mp he
      exact ⟨Y,hq,eu⟩
  obtain ⟨X,rfl,_⟩ := (h.fibre _).mp hp
  exact (show X ∈ A by rw [eq]; trivial)

omit [DecidableEq ι] in
/-- Without any prior assumption that candidates are common limits, equality
of the images on pairs of channels already determines the full family. -/
theorem Presents.by_pairs (h : Presents r d)
    (B : Submodule ℂ (Option κ → Mat ι))
    (closed : ∀ P ∈ B, ∀ Q ∈ B, P * Q ∈ B)
    (pairs : ∀ (p q : Option κ) (P : Option κ → Mat ι), (∃ Q ∈ B, Q p = P p ∧ Q q = P q) ↔
      ∃ Q, (∃ X, HasLimit r X Q) ∧ Q p = P p ∧ Q q = P q)
    (P : Option κ → Mat ι) : P ∈ B ↔ ∃ X, HasLimit r X P := by
  have sound (Q : Option κ → Mat ι) (hq : Q ∈ B) : ∃ X, HasLimit r X Q := by
    apply (h.compatible_iff Q).mp
    constructor
    · intro q i j hw
      obtain ⟨U,hu,he,_⟩ := (pairs q q Q).mp ⟨Q,hq,rfl,rfl⟩
      rw [← he]
      exact ((h.compatible_iff U).mpr hu).1 q i j hw
    · intro p q i j hp hj
      obtain ⟨U,hu,ep,eq⟩ := (pairs p q Q).mp ⟨Q,hq,rfl,rfl⟩
      rw [← ep,← eq]
      exact ((h.compatible_iff U).mpr hu).2 p q i j hp hj
  refine ⟨sound P,h.joint_of_each B closed ?_ P⟩
  intro q U hu
  obtain ⟨Q,hq,he,_⟩ := (pairs q q U).mpr ⟨U,hu,rfl,rfl⟩
  exact ⟨Q,hq,sound Q hq,he⟩

end
end GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit
