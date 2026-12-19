import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ContactCoordinates

/-!
# Intrinsic parameters after changing branch coordinates

Two laws with the same divisor g are compared up to independent algebra
automorphisms on the branches modulo pg, each inducing the identity modulo
p. Their complete invariant is the normalized list of weights in
k[X]/(g,p'). The velocity and the rest of the weights can be changed in
concert. The proof constructs an automorphism on each branch.
-/

namespace HTGeometry.ConstraintRelativity.Contact
open Polynomial Module
noncomputable section
variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
variable {p g f : k[X]} {A : Subalgebra k (Branches k ι)} {x y : Branches k ι}
  {o : ι} {u : ι → AdjoinRoot g} {v : AdjoinRoot g}

/-- The common parameter is fixed on the known part of each branch.
Every pair of lifts of corresponding jets must give the same decision. -/
def Related (p g : k[X]) (A B : Subalgebra k (Branches k ι)) :=
  ∃ e : ι → JetEquiv p g, (∀ i, Over p g (e i)) ∧
    ∀ x y : Branches k ι, (∀ i, AdjoinRoot.mk (p*g) (y i) = e i (AdjoinRoot.mk (p*g) (x i))) →
      (x ∈ B ↔ y ∈ A)

/-- The coefficient with which a linear change at site i acts on
its residual weight. -/
def moved (p : k[X]) (u : ι → AdjoinRoot g) (c : Branches k ι) :=
  fun i => u i * factor p g (c i)

def drift (u : ι → AdjoinRoot g) (v : AdjoinRoot g) (c : Branches k ι) :=
  v + ∑ i, u i * AdjoinRoot.mk g (c i)

/-- Equality in the quotient by the derivative, stated by divisibility. -/
def SameResidue (p : k[X]) (u w : ι → AdjoinRoot g) :=
  ∀ i, AdjoinRoot.mk g (derivative p) ∣ w i - u i

variable {c : Branches k ι} {w : ι → AdjoinRoot g} {s : AdjoinRoot g}

omit [Fintype ι] [DecidableEq ι] in
theorem compatible_fixed (o : ι)
    (he : ∀ i, AdjoinRoot.mk (p*g) (y i) = AdjoinRoot.mk (p*g) (adjust p (c i) (x i))) :
    Compatible p x ↔ Compatible p y := by
  have eq (i : ι) : AdjoinRoot.mk p (y i) = AdjoinRoot.mk p (x i) := by
    have := congrArg (reduce p g) (he i)
    rwa [reduce_mk,reduce_mk,adjust,map_add,map_mul,AdjoinRoot.mk_self,zero_mul,add_zero] at this
  rw [compatible_iff o,compatible_iff o]
  simp only [← AdjoinRoot.mk_eq_mk,eq]

omit [Fintype ι] [DecidableEq ι] in
private theorem adjusted_tuple (hd : g ∣ p) (f : k[X]) (z : Branches k ι)
    (he : ∀ i, AdjoinRoot.mk (p*g) (y i) =
      AdjoinRoot.mk (p*g) (adjust p (c i) (tuple p f z i))) :
    ∃ m, y = tuple p f m ∧ ∀ i, AdjoinRoot.mk g (m i) =
      factor p g (c i) * AdjoinRoot.mk g (z i) +
      AdjoinRoot.mk g (c i) * AdjoinRoot.mk g (derivative f) := by
  choose d hd' using fun i => AdjoinRoot.mk_eq_mk.mp (he i)
  let m := fun i => z i + c i * derivative (tuple p f z i) + g * d i
  refine ⟨m,?_,fun i => ?_⟩
  · funext i
    rw [sub_eq_iff_eq_add.mp (hd' i)]
    unfold adjust m tuple
    ring
  · simp only [m,tuple,map_add,derivative_mul,map_mul,AdjoinRoot.mk_self,zero_mul,add_zero,
      AdjoinRoot.mk_eq_zero.mpr hd,factor]
    ring

omit [DecidableEq ι] in
theorem transport (h : Parameters p g o u v) (hp : p ≠ 0) (f : k[X]) (z : Branches k ι)
    (he : ∀ i, AdjoinRoot.mk (p*g) (y i) =
      AdjoinRoot.mk (p*g) (adjust p (c i) (tuple p f z i))) :
    y ∈ realization h ↔ defect (moved p u c) (drift u v c) f z = 0 := by
  obtain ⟨m,rfl,hm⟩ := adjusted_tuple h.2.1 f z he
  rw [mem_realization h hp]
  have eq : defect u v f m = defect (moved p u c) (drift u v c) f z := by
    simp only [defect,hm,mul_add,Finset.sum_add_distrib,drift,moved,
      add_mul,Finset.sum_mul,mul_assoc]
    rw [add_assoc]
    exact congrArg (_ + ·) (add_comm _ _)
  rw [eq]

theorem related_iff (h : Parameters p g o u v) (h' : Parameters p g o w s)
    (hp : p ≠ 0) :
    Related p g (realization h) (realization h') ↔
      ∃ c : Branches k ι, (∀ i, IsUnit (factor p g (c i))) ∧
        ∀ f z, defect w s f z = 0 ↔ defect (moved p u c) (drift u v c) f z = 0 := by
  constructor
  · rintro ⟨e,he,H⟩
    choose c hc using fun i => displacement h.2.1 (he i)
    refine ⟨c,fun i => (coordinate_iff h.2.1 hp (c i)).mp ⟨e i,he i,hc i⟩,fun f z => ?_⟩
    let y := fun i => adjust p (c i) (tuple p f z i)
    have eq := H (tuple p f z) y (fun i => (hc i _).symm)
    rw [mem_realization h' hp,transport h hp f z (c := c) (fun _ => rfl)] at eq
    exact eq
  · rintro ⟨c,hu,H⟩
    choose e he hc using fun i => coordinate h.2.1 hp (c i) (hu i)
    refine ⟨e,he,fun x y hy => ?_⟩
    have ee (i : ι) : AdjoinRoot.mk (p*g) (y i) =
        AdjoinRoot.mk (p*g) (adjust p (c i) (x i)) := (hy i).trans (hc i _)
    by_cases hx : Compatible p x
    · obtain ⟨f,z,rfl⟩ := hx
      rw [mem_realization h' hp,transport h hp f z ee,H]
    · exact iff_of_false (fun hb => hx ((proper h').1 x hb))
        (fun ha => hx ((compatible_fixed o ee).mpr ((proper h).1 y ha)))

/-- Which unit weights are possible is invariant modulo p' even if the
reference coordinate also moves. -/
theorem residues (h : Parameters p g o u v) (h' : Parameters p g o w s)
    (hp : p ≠ 0) (he : Related p g (realization h) (realization h')) :
    SameResidue p u w := by
  obtain ⟨c,_,hc⟩ := (related_iff h h' hp).mp he
  intro i
  obtain ⟨a,ha⟩ := AdjoinRoot.mk_surjective (w i)
  have hz (r : ι → AdjoinRoot g) (t : AdjoinRoot g) :
      defect r t 0 (Pi.single i 1 - Pi.single o a) = r i - r o * w i := by
    have H := defect_sub r t 0 0 (Pi.single i 1) (Pi.single o a)
    rw [sub_zero,defect_spike,defect_spike,ha,map_one,mul_one] at H
    exact H
  have hi := (hc 0 (Pi.single i 1 - Pi.single o a)).mp (by rw [hz,h'.2.2.1,one_mul,sub_self])
  rw [hz,sub_eq_zero,moved,moved,h.2.2.1,one_mul,factor,factor] at hi
  refine ⟨u i * AdjoinRoot.mk g (c i) - AdjoinRoot.mk g (c o) * w i,?_⟩
  calc
    _ = (u i * (1 + AdjoinRoot.mk g (derivative p) * AdjoinRoot.mk g (c i))
        - (1 + AdjoinRoot.mk g (derivative p) * AdjoinRoot.mk g (c o)) * w i)
        + (w i - u i) := by rw [hi,sub_self,zero_add]
    _ = _ := by ring

/-- The correction needed to reach the desired velocity is killed by
p'. It can be put on a single site without altering any weight. -/
private theorem balance (h : Parameters p g o u v) (h' : Parameters p g o w s)
    (he : SameResidue p u w) :
    ∃ a : ι → AdjoinRoot g, (∀ i, w i - u i = AdjoinRoot.mk g (derivative p) * a i) ∧
      v + ∑ i, a i = s := by
  choose b hb using he
  let z := s - v - ∑ i, b i
  have hz : AdjoinRoot.mk g (derivative p) * z = 0 := by
    have eq := Finset.sum_congr (s₁ := Finset.univ) (f := fun i => w i - u i)
      (g := fun i => AdjoinRoot.mk g (derivative p) * b i) rfl (fun i _ => hb i)
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,h.2.2.2.2,h'.2.2.2.2] at eq
    unfold z
    rw [mul_sub,← eq]
    ring
  refine ⟨b + Pi.single o z,fun i => ?_,?_⟩
  · by_cases hi : i = o
    · subst i; rw [Pi.add_apply,Pi.single_eq_same,mul_add,hz,add_zero,hb]
    · rw [Pi.add_apply,Pi.single_eq_of_ne hi,add_zero,hb]
  · simp only [Pi.add_apply,Finset.sum_add_distrib,Finset.sum_pi_single',Finset.mem_univ,if_true]
    unfold z
    ring

/-- Construct legal coordinate changes with all the desired weights
and the desired velocity simultaneously. -/
theorem transfers (h : Parameters p g o u v) (h' : Parameters p g o w s)
    (he : SameResidue p u w) :
    ∃ c : Branches k ι, (∀ i, IsUnit (factor p g (c i))) ∧
      moved p u c = w ∧ drift u v c = s := by
  obtain ⟨a,ha,hs⟩ := balance h h' he
  choose b hb using fun i => (h.2.2.2.1 i).dvd (a := a i)
  choose c hc using fun i => AdjoinRoot.mk_surjective (b i)
  have hw (i : ι) : u i * factor p g (c i) = w i := by
    rw [factor,hc,show w i = _ from sub_eq_iff_eq_add.mp (ha i),hb]
    ring
  refine ⟨c,fun i => ?_,funext hw,?_⟩
  · obtain ⟨d,hd⟩ := (h'.2.2.2.1 i).exists_right_inv
    refine IsUnit.of_mul_eq_one (u i * d) ?_
    rw [← mul_assoc,mul_comm _ (u i),hw,hd]
  · unfold drift
    simp only [hc,← hb]
    exact hs

/-- At fixed monic divisor, the complete orbit invariant is the list
of normalized weights reduced modulo the derivative of the contact. -/
theorem orbits (h : Parameters p g o u v) (h' : Parameters p g o w s) (hp : p ≠ 0) :
    Related p g (realization h) (realization h') ↔ SameResidue p u w := by
  refine ⟨residues h h' hp,fun he => ?_⟩
  obtain ⟨c,hc,rfl,rfl⟩ := transfers h h' he
  exact (related_iff h h' hp).mpr ⟨c,hc,fun _ _ => Iff.rfl⟩

theorem unramified (h : Parameters p g o u v) (h' : Parameters p g o w s)
    (hp : p ≠ 0) (hd : IsUnit (AdjoinRoot.mk g (derivative p))) :
    Related p g (realization h) (realization h') :=
  (orbits h h' hp).mpr (fun _ => hd.dvd)

theorem zero_derivative (h : Parameters p g o u v) (h' : Parameters p g o w s)
    (hp : p ≠ 0) (hd : g ∣ derivative p) :
    Related p g (realization h) (realization h') ↔ u = w := by
  rw [orbits h h' hp,SameResidue,funext_iff]
  simp only [AdjoinRoot.mk_eq_zero.mpr hd,zero_dvd_iff,sub_eq_zero,eq_comm]

omit [DecidableEq ι] in
theorem sum_weights (h : Parameters p g o u v) :
    AdjoinRoot.mk g (derivative p) ∣ ∑ i, u i :=
  ⟨v,h.2.2.2.2.trans (mul_comm _ _)⟩

end
end HTGeometry.ConstraintRelativity.Contact
