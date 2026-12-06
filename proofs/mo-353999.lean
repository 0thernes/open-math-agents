import OMAStatements.S_mo_353999

namespace OMA.IsogenyDescent

open OMA.S_mo_353999

private theorem group_descent {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (m : ℕ) (f : A →+ B) (g : B →+ A) (hf : ∀ x, g (f x) = m • x) :
    Descent m f g := by
  let t := nsmulAddMonoidHom (α := A) m
  have hcomp : g.comp f = t := by ext x; exact hf x
  have him : t.ker.map f = f.range ⊓ g.ker := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨a,rfl⟩, (hf a).trans ha⟩
    · rintro ⟨⟨a,rfl⟩,ha⟩
      exact ⟨a,(hf a).symm.trans ha,rfl⟩
  have hsub : t.range ≤ g.range := by
    rintro _ ⟨a,rfl⟩
    exact ⟨f a,hf a⟩
  let D := (t.ker.map f).comap g.ker.subtype
  let i : (g.ker ⧸ D) →+ (B ⧸ f.range) :=
    QuotientAddGroup.map D f.range g.ker.subtype (by
      intro x hx
      change (x:B) ∈ t.ker.map f at hx
      exact (him ▸ hx).1)
  let j : (B ⧸ f.range) →+ (A ⧸ t.range) :=
    QuotientAddGroup.map f.range t.range g (by
      rintro _ ⟨a,rfl⟩
      exact ⟨a,(hf a).symm⟩)
  let q : (A ⧸ t.range) →+ (A ⧸ g.range) :=
    QuotientAddGroup.map t.range g.range (AddMonoidHom.id A) hsub
  have hi (x : g.ker) : i (QuotientAddGroup.mk x) = QuotientAddGroup.mk (x:B) := rfl
  have hj (x : B) : j (QuotientAddGroup.mk x) = QuotientAddGroup.mk (g x) := rfl
  have hq (x : A) : q (QuotientAddGroup.mk x) = QuotientAddGroup.mk x := rfl
  have hinj : Function.Injective i := by
    apply (AddMonoidHom.ker_eq_bot_iff i).mp
    apply le_antisymm _ bot_le
    intro z hz
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective z
    change i (QuotientAddGroup.mk x) = 0 at hz
    rw [hi, QuotientAddGroup.eq_zero_iff] at hz
    apply (QuotientAddGroup.eq_zero_iff x).2
    change (x:B) ∈ t.ker.map f
    rw [him]
    exact ⟨hz,x.property⟩
  have hji : i.range = j.ker := by
    apply le_antisymm
    · rintro z ⟨v,rfl⟩
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective v
      change j (i (QuotientAddGroup.mk x)) = 0
      rw [hi,hj]
      simpa using congrArg (QuotientAddGroup.mk' t.range) (show g (x:B) = 0 from x.property)
    · intro z hz
      obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective z
      change j (QuotientAddGroup.mk b) = 0 at hz
      rw [hj, QuotientAddGroup.eq_zero_iff] at hz
      obtain ⟨a,ha⟩ := hz
      have hy : b - f a ∈ g.ker := by
        change g (b-f a) = 0
        rw [map_sub, hf, ← ha]
        exact sub_self _
      refine ⟨QuotientAddGroup.mk (⟨b-f a,hy⟩ : g.ker),?_⟩
      rw [hi]
      change (QuotientAddGroup.mk' f.range) (b - f a) = (QuotientAddGroup.mk' f.range) b
      rw [map_sub, show (QuotientAddGroup.mk' f.range) (f a) = 0 from
        (QuotientAddGroup.eq_zero_iff _).2 ⟨a,rfl⟩, sub_zero]
  have hqj : j.range = q.ker := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective v
      change q (j (QuotientAddGroup.mk b)) = 0
      rw [hj,hq]
      exact (QuotientAddGroup.eq_zero_iff _).2 ⟨b,rfl⟩
    · intro z hz
      obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective z
      change q (QuotientAddGroup.mk a) = 0 at hz
      rw [hq, QuotientAddGroup.eq_zero_iff] at hz
      obtain ⟨b,rfl⟩ := hz
      exact ⟨QuotientAddGroup.mk b,hj b⟩
  have hsur : Function.Surjective q := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective z
    exact ⟨QuotientAddGroup.mk x,hq x⟩
  refine ⟨⟨i,j,q,hi,hj,hq,hinj,hji,hqj,hsur⟩,?_,?_⟩
  · have hmap : t.range = f.range.map g := by rw [← hcomp, AddMonoidHom.range_comp]
    change t.range.index * D.index = f.range.index * g.range.index
    have hc : D.index = f.range.relIndex g.ker := by
      change (t.ker.map f).relIndex g.ker = _
      rw [him,AddSubgroup.inf_relIndex_right]
    rw [hmap,AddSubgroup.index_map,hc]
    have hx : f.range.relIndex g.ker * (f.range ⊔ g.ker).index = f.range.index := by
      rw [← AddSubgroup.relIndex_sup_left]
      exact AddSubgroup.relIndex_mul_index le_sup_left
    rw [← hx]
    ac_rfl
  · intro S T hs ht
    let V := AddSubgroup.closure ((QuotientAddGroup.mk' t.range) '' (g '' S ∪ T))
    have hs' : j.range ≤ V := by
      have htop : ⊤ ≤ V.comap j := by
        rw [← hs]
        apply (AddSubgroup.closure_le _).mpr
        rintro _ ⟨b,hb,rfl⟩
        exact AddSubgroup.subset_closure ⟨g b,Or.inl ⟨b,hb,rfl⟩,rfl⟩
      rintro _ ⟨z,rfl⟩
      exact htop (AddSubgroup.mem_top z)
    have ht' : V.map q = ⊤ := by
      apply top_unique
      rw [← ht]
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨a,ha,rfl⟩
      exact ⟨QuotientAddGroup.mk a,AddSubgroup.subset_closure ⟨a,Or.inr ha,rfl⟩,hq a⟩
    apply top_unique
    intro z _
    have hz : q z ∈ V.map q := ht' ▸ AddSubgroup.mem_top _
    obtain ⟨v,hv,he⟩ := hz
    have hdiff : z - v ∈ q.ker := by
      change q (z-v) = 0
      rw [map_sub, he, sub_self]
    rw [← hqj] at hdiff
    change z ∈ V
    simpa only [sub_add_cancel] using V.add_mem (hs' hdiff) hv

end OMA.IsogenyDescent

theorem OMA.solution : type_of% @OMA.S_mo_353999.main := by
  constructor
  · intro K _ _ _ E E' _ _ m φ ψ _ h
    exact OMA.IsogenyDescent.group_descent m φ ψ h
  · intro m _
    constructor
    · rw [Int.index_zmultiples]
      rfl
    · intro y
      obtain ⟨z,rfl⟩ := ZMod.intCast_surjective y
      exact ⟨z,by simp⟩
