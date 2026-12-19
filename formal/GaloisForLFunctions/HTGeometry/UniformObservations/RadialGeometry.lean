import GaloisForLFunctions.HTGeometry.UniformObservations.Distance

/-!
# One distance function detects the rectangle

Assume only the unordered pair experiment. Conservation of distance
from one reference point across the resulting exchanges forces the
absence of a claw everywhere. Thus a single conserved distance is
equivalent to conservation from every point and to existence of a
binary response. The argument is independent of finiteness.
-/

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

open Activation

variable {E : Type*} {N : Set (Set E)} {o a b x y z : E}

namespace Conserved

variable (p : Pairs N) (c : Conserved N (distance N o))

include p c

/-- Two points at distance two with a common neighbour at distance
at most one have to touch. A square would need distance at least three. -/
theorem same_arm (fx : ¬ Touch N o x) (fy : ¬ Touch N o y)
    (oa : Touch N o a) (xa : Touch N x a) (ay : Touch N a y) : Touch N x y := by
  by_contra n
  obtain ⟨w,u⟩ := p.second n xa ay
  have e := c (p.reciprocal n u)
  have u₁ := distance_two.mpr fx
  have u₂ := distance_two.mpr fy
  have lo : distance N o a ≠ 2 := fun h => (distance_two.mp h) oa
  have ub := distance_bound N o a
  have v := distance_bound N o w
  omega

/-- Three compatible neighbours at the reference point are impossible.
Complete the first two and compare the new point with the third. Neither
of their blockers could be at distance at most one. -/
theorem at_origin (u : Touch N o x) (v : Touch N o y) (w : Touch N o z) :
    Touch N x y ∨ Touch N y z ∨ Touch N x z := by
  by_contra n
  have xy : ¬ Touch N x y := fun t => n (.inl t)
  have yz : ¬ Touch N y z := fun t => n (.inr (.inl t))
  have xz : ¬ Touch N x z := fun t => n (.inr (.inr t))
  obtain ⟨d,e⟩ := p.second xy u.flip v
  have avoid {a} (oa : Touch N o a) (ad : Touch N a d) (az : Touch N a z) : False :=
    ((e.2 a).mp ⟨oa,ad⟩).elim (fun g => xz (g ▸ az)) (fun g => yz (g ▸ az))
  have dz : ¬ Touch N d z := fun t => avoid w t.flip (.inl rfl)
  obtain ⟨a,b,q⟩ := p.partner dz
  have fa : ¬ Touch N o a := fun t => avoid t q.left.1 q.right.1
  have fb : ¬ Touch N o b := fun t => avoid t q.left.2.flip q.right.2.flip
  have g := c q
  rw [distance_two.mpr fa,distance_two.mpr fb,distance_two.mpr e.1] at g
  exact distance_two.mp (by omega : distance N o z = 2) w

/-- Touching points in the outer layer share a neighbour in the inner
layer. Otherwise choose a different near neighbour of each and complete
the square between those. The resulting diamond is forbidden. -/
theorem share_near (fx : ¬ Touch N o x) (fy : ¬ Touch N o y) (xy : Touch N x y) :
    ∃ a, Touch N o a ∧ Touch N a x ∧ Touch N a y := by
  by_contra n
  obtain ⟨a,_,l⟩ := p.partner fx
  have oa := l.left.1.flip
  have ax := l.right.1
  have pick : ∃ b, Touch N o b ∧ Touch N b y ∧ ¬ Touch N a b := by
    obtain ⟨r,s,q⟩ := p.partner fy
    by_cases ar : Touch N a r
    · have as' : ¬ Touch N a s := by
        intro t
        have e := p.noDiamond q.1 ar.flip t q.left.1 q.left.2 oa.flip
        exact fx (e ▸ ax)
      exact ⟨s,q.left.2,q.right.2.flip,as'⟩
    exact ⟨r,q.left.1.flip,q.right.1,ar⟩
  obtain ⟨b,ob,by',ab⟩ := pick
  have xb : ¬ Touch N x b := fun t => n ⟨b,ob,t.flip,by'⟩
  obtain ⟨d,g⟩ := p.second ab oa.flip ob
  have xd := same_arm p c fx g.1 oa ax.flip g.left.2
  have yd := same_arm p c fy g.1 ob by'.flip g.right.2
  have eq := p.noDiamond xb xy by'.flip xd g.right.2.flip yd
  exact n ⟨a,oa,ax,eq.symm ▸ g.left.2⟩

omit p c in
private theorem two_cliques {s t : E → Prop}
    (l : ∀ ⦃a b⦄, s a → s b → Touch N a b)
    (r : ∀ ⦃a b⦄, t a → t b → Touch N a b)
    (u : s x ∨ t x) (v : s y ∨ t y) (w : s z ∨ t z) :
    Touch N x y ∨ Touch N y z ∨ Touch N x z := by
  rcases u with u|u <;> rcases v with v|v
  · exact .inl (l u v)
  · exact .inr (w.elim (fun a => .inr (l u a)) (fun a => .inl (r v a)))
  · exact .inr (w.elim (fun a => .inl (l v a)) (fun a => .inr (r u a)))
  exact .inl (r u v)

theorem noClaw : NoClaw N := by
  intro a x y z u v w
  by_cases e : o = a
  · subst a
    exact at_origin p c u v w
  by_cases oa : Touch N o a
  · let i : Link N := ⟨o,a,e,oa⟩
    let far (b) := ¬ Touch N o b ∧ Touch N a b
    have split {b} (t : Touch N a b) : b ∈ i.line ∨ far b := by
      by_cases j : Touch N o b
      · exact .inl ⟨j,t⟩
      exact .inr ⟨j,t⟩
    exact two_cliques (s := fun b => b ∈ i.line) (t := far)
      (fun _ _ => i.clique p.noDiamond)
      (fun _ _ f g => same_arm p c f.1 g.1 oa f.2.flip g.2) (split u) (split v) (split w)
  obtain ⟨b,d,q⟩ := p.partner oa
  have t := p.reciprocal oa q
  let i : Link N := ⟨a,b,fun g => oa (g.symm ▸ q.left.1.flip),q.right.1.flip⟩
  let j : Link N := ⟨a,d,fun g => oa (g.symm ▸ q.left.2),q.right.2⟩
  have split {s} (edge : Touch N a s) : s ∈ i.line ∨ s ∈ j.line := by
    have common : ∃ r, Touch N o r ∧ Touch N r a ∧ Touch N r s := by
      by_cases g : Touch N o s
      · exact ⟨s,g,edge.flip,.inl rfl⟩
      exact share_near p c oa g edge
    obtain ⟨r,or',ra,rs⟩ := common
    rcases (t.2 r).mp ⟨or',ra⟩ with g|g
    · exact .inl ⟨edge,(show Touch N b s from g ▸ rs)⟩
    exact .inr ⟨edge,(show Touch N d s from g ▸ rs)⟩
  exact two_cliques (s := fun s => s ∈ i.line) (t := fun s => s ∈ j.line)
    (fun _ _ => i.clique p.noDiamond) (fun _ _ => j.clique p.noDiamond)
    (split u) (split v) (split w)

end Conserved

/-- At any one specified origin. The test itself has no choice of
orientation, endpoint labels or candidate response. -/
theorem single_origin (o : E) :
    Pairs N ∧ Conserved N (distance N o) ↔ ∃ m, Binary.Responds N m := by
  constructor
  · rintro ⟨p,c⟩
    exact (Binary.exists_iff _).mpr ⟨p.connected,c.noClaw p,p.noDiamond,p.squares⟩
  · rintro ⟨m,h⟩
    exact ⟨h.pairs,h.conserves_distance o⟩

theorem any_origin (p : Pairs N) (c : Conserved N (distance N o)) (a : E) :
    Conserved N (distance N a) := by
  obtain ⟨_,h⟩ := (single_origin o).mp ⟨p,c⟩
  exact h.conserves_distance a

#print axioms Conserved.same_arm
#print axioms Conserved.at_origin
#print axioms Conserved.share_near
#print axioms Conserved.noClaw
#print axioms single_origin
#print axioms any_origin

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
