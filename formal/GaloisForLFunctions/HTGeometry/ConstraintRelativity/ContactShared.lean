import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ContactLifts
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ContactOrbits

/-!
# Shared and independent changes of coordinates

A shared reparametrization over the common data fixes every joint
algebra. Independent reparametrizations can identify an entire fibre
if the derivative generates the kernel of reduction. Where that kernel
is killed by the derivative there is an obstruction to symmetric
extension. Both effects can occur in the same restriction.
-/
namespace HTGeometry.ConstraintRelativity.Contact
open Polynomial Module
noncomputable section
variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
variable {p g f : k[X]} {A : Subalgebra k (Branches k ι)} {x y : Branches k ι}
  {o : ι} {u : ι → AdjoinRoot g} {v : AdjoinRoot g}

/-- Applying one coordinate change on every branch multiplies the
defect by a unit. This works without symmetry of the law. -/
theorem shared (h : Parameters p g o u v) (hp : p ≠ 0)
    {e : JetEquiv p g} (he : Over p g e)
    (hy : ∀ i, AdjoinRoot.mk (p*g) (y i) = e (AdjoinRoot.mk (p*g) (x i))) :
    x ∈ realization h ↔ y ∈ realization h := by
  obtain ⟨c,hc⟩ := displacement h.2.1 he
  have ha (i) : AdjoinRoot.mk (p*g) (y i) =
      AdjoinRoot.mk (p*g) (adjust p c (x i)) := (hy i).trans (hc _)
  have hu := (coordinate_iff h.2.1 hp c).mp ⟨e,he,hc⟩
  by_cases hx : Compatible p x
  · obtain ⟨f,z,rfl⟩ := hx
    rw [mem_realization h hp,transport (c := fun _ => c) h hp f z ha]
    have hv : drift u v (fun _ => c) = v * factor p g c := by
      rw [drift,← Finset.sum_mul,h.2.2.2.2,factor,mul_add,mul_one,mul_assoc]
    have eq : defect (moved p u (fun _ => c)) (drift u v (fun _ => c)) f z =
        defect u v f z * factor p g c := by
      rw [hv,defect,defect,add_mul,Finset.sum_mul,mul_right_comm v]
      exact congrArg (_ + ·) (Finset.sum_congr rfl (fun i _ => mul_right_comm (u i) _ _))
    rw [eq]
    exact ⟨fun hz => by rw [hz,zero_mul],fun hz => hu.mul_right_cancel (by rw [hz,zero_mul])⟩
  · exact iff_of_false (fun h' => hx ((proper h).1 x h'))
      (fun h' => hx ((compatible_fixed (c := fun _ => c) o ha).mpr ((proper h).1 y h')))

variable {q : k[X]}

omit [Fintype ι] [DecidableEq ι] in
theorem kernel_iff (hd : q ∣ g) (a : AdjoinRoot g) :
    project hd a = 0 ↔ AdjoinRoot.mk g q ∣ a := by
  constructor
  · obtain ⟨b,rfl⟩ := AdjoinRoot.mk_surjective a
    rw [project_mk,AdjoinRoot.mk_eq_zero]
    exact fun h => map_dvd _ h
  · rintro ⟨b,rfl⟩
    rw [map_mul,project_mk,AdjoinRoot.mk_self,zero_mul]

namespace Coordinates

variable {a : ι → AdjoinRoot q} {b : AdjoinRoot q}

theorem reduces_iff (hp : p ≠ 0) (hn : 2 < Fintype.card ι)
    (h : Parameters p q o a b) (H : Parameters p g o u v) (hd : q ∣ g) :
    (realization H).toSubmodule ⊔ multiples ι (p*q) = (realization h).toSubmodule ↔
      project hd ∘ u = a ∧ project hd v = b := by
  rw [reduced_law hp hn H h.1 hd]
  constructor
  · intro e
    exact unique_parameters hp (H.lower h.1 hd) h (SetLike.ext fun _ => SetLike.ext_iff.mp e _)
  · rintro ⟨rfl,rfl⟩
    rfl

theorem one_orbit (hp : p ≠ 0) (hn : 2 < Fintype.card ι)
    (h : Parameters p q o a b) (hd : q ∣ g)
    (hf : AdjoinRoot.mk g (derivative p) ∣ AdjoinRoot.mk g q) (A B : Fibre g h) :
    Related p g A.val B.val := by
  obtain ⟨_,⟨u,v,H,rfl⟩,ha⟩ := A
  obtain ⟨_,⟨w,s,J,rfl⟩,hb⟩ := B
  have ha' := ((reduces_iff hp hn h H hd).mp ha).1
  have hb' := ((reduces_iff hp hn h J hd).mp hb).1
  apply (orbits H J hp).mpr
  intro i
  apply hf.trans
  rw [← kernel_iff hd,map_sub,sub_eq_zero]
  exact congrFun (hb'.trans ha'.symm) i

abbrev Symmetric (g : k[X]) (h : Parameters p q o a b) :=
  {A : Fibre g h // Invariant A.val}

omit [Fintype ι] [DecidableEq ι] in
theorem constant_product (hd : q ∣ g) (hdp : g ∣ q * derivative p)
    {c d : AdjoinRoot g} (he : project hd c = project hd d) :
    c * AdjoinRoot.mk g (derivative p) = d * AdjoinRoot.mk g (derivative p) := by
  have hk : AdjoinRoot.mk g q ∣ c-d := by rw [← kernel_iff hd,map_sub,he,sub_self]
  obtain ⟨z,hz⟩ := hk
  rw [← sub_eq_zero,← sub_mul,hz,mul_right_comm,← map_mul,AdjoinRoot.mk_eq_zero.mpr hdp,zero_mul]

/-- Every weight of a symmetric extension is forced. Only the
velocity can vary, in the kernel of restriction. -/
theorem symmetric_iff (hp : p ≠ 0) (hn : 2 < Fintype.card ι)
    (h : Parameters p q o a b) (hg : g.Monic) (hgp : g ∣ p) (hd : q ∣ g) :
    Nonempty (Symmetric g h) ↔ (∀ i, a i = 1) ∧
      ∃ c, project hd c = b ∧ c * AdjoinRoot.mk g (derivative p) = (Fintype.card ι : AdjoinRoot g) := by
  constructor
  · rintro ⟨⟨⟨_,⟨x,y,H,rfl⟩,hr⟩,hi⟩⟩
    have hx := (invariant_iff H hp hn).mp hi
    have e := (reduces_iff hp hn h H hd).mp hr
    refine ⟨fun i => ?_,y,e.2,?_⟩
    · rw [← e.1,Function.comp_apply,hx,map_one]
    · simpa only [hx,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using
        H.2.2.2.2.symm
  · rintro ⟨ha,c,hc,he⟩
    have H : Parameters p g o (fun _ => 1) c := by
      refine ⟨hg,hgp,rfl,fun _ => isUnit_one,?_⟩
      rw [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    refine ⟨⟨⟨realization H,⟨_,_,H,rfl⟩,(reduces_iff hp hn h H hd).mpr
      ⟨funext fun i => (map_one _).trans (ha i).symm,hc⟩⟩,?_⟩⟩
    exact (invariant_iff H hp hn).mpr fun _ => rfl

/-- A single obstruction decides extension when the derivative kills
the kernel of reduction. Any lift of the lower velocity computes it. -/
theorem obstruction (hp : p ≠ 0) (hn : 2 < Fintype.card ι)
    (h : Parameters p q o a b) (hg : g.Monic) (hgp : g ∣ p) (hd : q ∣ g)
    (hdp : g ∣ q * derivative p) {c : AdjoinRoot g} (hc : project hd c = b) :
    Nonempty (Symmetric g h) ↔ Invariant (realization h) ∧
      c * AdjoinRoot.mk g (derivative p) = (Fintype.card ι : AdjoinRoot g) := by
  rw [symmetric_iff hp hn h hg hgp hd,invariant_iff h hp hn]
  refine and_congr_right fun _ => ⟨?_,fun he => ⟨c,hc,he⟩⟩
  rintro ⟨y,hy,he⟩
  exact (constant_product hd hdp (hc.trans hy.symm)).trans he

/-- In the unobstructed case every lift of the velocity is legal. -/
def moveVelocity (hp : p ≠ 0) (hn : 2 < Fintype.card ι)
    (h : Parameters p q o a b) (hg : g.Monic) (hgp : g ∣ p) (hd : q ∣ g)
    (hdp : g ∣ q * derivative p) {c : AdjoinRoot g} (hc : project hd c = b)
    (ha : ∀ i, a i = 1)
    (he : c * AdjoinRoot.mk g (derivative p) = (Fintype.card ι : AdjoinRoot g))
    (z : LinearMap.ker (project hd).toLinearMap) : Symmetric g h := by
  have hz : project hd (c+z.val) = b := by
    rw [map_add,hc,show project hd z.val = 0 from z.property,add_zero]
  have H : Parameters p g o (fun _ => 1) (c+z.val) := by
    refine ⟨hg,hgp,rfl,fun _ => isUnit_one,?_⟩
    rw [constant_product hd hdp (hz.trans hc.symm),he,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_one]
  exact ⟨⟨realization H,⟨_,_,H,rfl⟩,(reduces_iff hp hn h H hd).mpr
    ⟨funext fun i => (map_one (project hd)).trans (ha i).symm,hz⟩⟩,
    (invariant_iff H hp hn).mpr fun _ => rfl⟩

theorem symmetric_fibre (hp : p ≠ 0) (hn : 2 < Fintype.card ι)
    (h : Parameters p q o a b) (hg : g.Monic) (hgp : g ∣ p) (hd : q ∣ g)
    (hdp : g ∣ q * derivative p) (hs : Nonempty (Symmetric g h)) :
    Nonempty (LinearMap.ker (project hd).toLinearMap ≃ Symmetric g h) := by
  obtain ⟨ha,c,hc,he⟩ := (symmetric_iff hp hn h hg hgp hd).mp hs
  refine ⟨Equiv.ofBijective (moveVelocity hp hn h hg hgp hd hdp hc ha he) ⟨?_,?_⟩⟩
  · intro x y hxy
    have eq := congrArg (fun z : Symmetric g h => z.val.val) hxy
    dsimp only [moveVelocity] at eq
    exact Subtype.ext (add_left_cancel (unique_parameters hp _ _ eq).2)
  · rintro ⟨⟨_,⟨x,y,H,rfl⟩,hr⟩,hi⟩
    have hx := (invariant_iff H hp hn).mp hi
    have hy := ((reduces_iff hp hn h H hd).mp hr).2
    have hz : y-c ∈ LinearMap.ker (project hd).toLinearMap := by
      change project hd (y-c) = 0
      rw [map_sub,hc,hy,sub_self]
    refine ⟨⟨y-c,hz⟩,Subtype.ext (Subtype.ext (SetLike.ext fun w => ?_))⟩
    change (∃ f z, w = tuple p f z ∧ defect (fun _ => 1) (c+(y-c)) f z = 0) ↔
      ∃ f z, w = tuple p f z ∧ defect x y f z = 0
    rw [add_sub_cancel,show x = (fun _ => 1) from funext hx]

theorem symmetric_count [Finite k] (hp : p ≠ 0) (hn : 2 < Fintype.card ι)
    (h : Parameters p q o a b) (hg : g.Monic) (hgp : g ∣ p) (hd : q ∣ g)
    (hdp : g ∣ q * derivative p) (hs : Nonempty (Symmetric g h)) :
    Nat.card (Symmetric g h) = (Nat.card k)^(g.natDegree - q.natDegree) := by
  obtain ⟨e⟩ := symmetric_fibre hp hn h hg hgp hd hdp hs
  haveI := (AdjoinRoot.powerBasis hg.ne_zero).finite
  have f := (Module.finBasisOfFinrankEq k _ (kernel_dimension hd h.1.ne_zero hg.ne_zero)).equivFun
  rw [← Nat.card_congr e,Nat.card_congr f.toEquiv,Nat.card_fun,Nat.card_fin]

end Coordinates

end
end HTGeometry.ConstraintRelativity.Contact
