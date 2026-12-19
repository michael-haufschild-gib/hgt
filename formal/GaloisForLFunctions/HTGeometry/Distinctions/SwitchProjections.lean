import GaloisForLFunctions.HTGeometry.Distinctions.RecordSwitch

/-!
# All free projections survive the change

In each local chart the change is reversible. At the centre undo it
by changing a and b together. At a or b change the centre alone. All
other projections are unaffected. The corrections preserve both tests
that determined whether to make the change.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Records

variable {E X : Type*}

namespace Five
variable (t : Five X) (e : E ≃ Slot X)

def correction (p : X) (w : Set E) : Prop :=
  w ∈ cuts e ∧ link e t.ab ∉ w ∧ link e t.cd ∉ w ∧
    ∀ x ∈ node e p, x ∈ w ↔ x ∈ t.window e

theorem centre :
    t.correction e t.o (toggle (node e t.a) (node e t.b)) := by
  refine ⟨closed e (node_mem e _) (node_mem e _),?_,?_,?_⟩
  · rw [mem_toggle,link_node,link_node]; tauto
  · simp only [mem_toggle,link_node,t.ac,t.ad,t.bc,t.bd]; tauto
  intro x u
  obtain ⟨q,n,rfl⟩ := link_from e u
  rw [mem_toggle,mark,link_node,link_node,link_node]
  have d : t.a = q → t.b = q → False := fun i j => t.ab (i.trans j.symm)
  have f := t.oa.symm
  have g := t.ob.symm
  tauto

theorem arm {p : X} (h : p = t.a ∨ p = t.b) : t.correction e p (node e t.o) := by
  refine ⟨node_mem e _,?_,?_,?_⟩
  · rw [link_node]; exact fun k => k.elim t.oa t.ob
  · rw [link_node]; exact fun k => k.elim t.oc t.od
  intro x u
  rw [mark]
  exact ⟨fun v => ⟨v,h.elim (fun k => .inl (k ▸ u)) (fun k => .inr (k ▸ u))⟩,And.left⟩

theorem away {p : X} (i : p ≠ t.o) (j : p ≠ t.a) (k : p ≠ t.b) : t.correction e p ∅ := by
  refine ⟨blank e,fun h => h.elim,fun h => h.elim,?_⟩
  intro x u
  apply iff_of_false (fun h => h.elim)
  intro m
  rcases m with rfl|m
  · exact ((link_node e _ p).mp u).elim i j
  have z : x = link e t.ob := m
  rw [z,link_node] at u
  exact u.elim i k

theorem correctable (p : X) : ∃ w, t.correction e p w := by
  by_cases i : p = t.o
  · subst p; exact ⟨_,t.centre e⟩
  by_cases h : p = t.a ∨ p = t.b
  · exact ⟨_,t.arm e h⟩
  exact ⟨_,t.away e i (fun j => h (.inl j)) (fun k => h (.inr k))⟩

theorem matching (p : X) {r : Set E} (i : r ∈ cuts e) :
    ∃ a ∈ t.table e, ∀ x ∈ node e p, x ∈ a ↔ x ∈ r := by
  by_cases h : t.active e r
  · obtain ⟨w,j,f,g,b⟩ := t.correctable e p
    have a : t.active e (toggle r w) :=
      ⟨fun k => f (k.mp h.1),fun k => g (k.mp h.2)⟩
    refine ⟨_,⟨_,closed e i j,rfl⟩,?_⟩
    intro x u
    rw [write,if_pos a,mem_toggle,mem_toggle,b x u]
    tauto
  exact ⟨_,⟨_,i,rfl⟩,fun _ _ => by rw [write,if_neg h]⟩

theorem free [Nontrivial X] (p : X) : Free (t.table e) (node e p) := by
  refine ⟨t.star e p,node_nonempty e p,?_⟩
  intro T
  obtain ⟨r,k⟩ := prescribe e p T
  obtain ⟨a,i,g⟩ := t.matching e p r.property
  refine ⟨⟨a,i⟩,?_⟩
  rw [← k]
  exact Set.ext fun x => g x.val x.property

theorem chart [Finite X] [Finite E] [Nontrivial X] : Chart e (t.table e) := by
  intro r
  refine ⟨t.no_extra e,?_⟩
  rintro ⟨p,rfl⟩
  exact t.free e p

theorem saturated [Finite X] [Finite E] [Nontrivial X] (m : Third X) :
    Saturated (t.table e) := (t.chart e).saturated m (t.count e).le

theorem defective : t.window e ∉ cuts e := by
  intro i
  have h := cut_parity e i t.oa t.oc t.ac
  have v : link e t.oa ∈ t.window e := .inl rfl
  have j : link e t.oc ∉ t.window e := by
    rw [mark,link_node,link_node,link_node]
    exact fun l => l.2.elim (fun f => f.elim t.oa.symm t.ac)
      (fun f => f.elim t.ob.symm t.bc)
  have k : link e t.ac ∉ t.window e := by
    rw [mark,link_node]
    exact fun l => l.1.elim t.oa t.oc
  exact k (h.mpr fun l => j (l.mp v))

theorem cancel_toggle (r s : Set E) : toggle r (toggle r s) = s := by
  ext x
  simp only [mem_toggle]
  tauto

/-- Two free rows have a disagreement record missing from the table. -/
theorem missing : toggle (node e t.a) (node e t.c) ∉ t.table e := by
  let r := toggle (node e t.a) (node e t.c)
  have a : t.active e r := by
    simp only [active,r,mem_toggle,link_node,t.ac.symm,t.bc.symm,t.ac,t.ad]
    tauto
  rintro ⟨w,i,k⟩
  have u : t.write e r = w := by rw [show r = t.write e w from k.symm,t.involution]
  rw [write,if_pos a] at u
  have v := closed e (closed e (node_mem e t.a) (node_mem e t.c)) i
  change toggle r w ∈ cuts e at v
  rw [← u,cancel_toggle] at v
  exact t.defective e v

theorem not_optimal [Finite E] : ¬Optimal (t.table e) :=
  fun h => t.missing e (h.closed (t.star e t.a) (t.star e t.c))

end Five

#print axioms Five.correctable
#print axioms Five.matching
#print axioms Five.free
#print axioms Five.chart
#print axioms Five.saturated
#print axioms Five.missing
#print axioms Five.not_optimal

end Records

end GaloisForLFunctions.HTGeometry.Distinctions
