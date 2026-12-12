import Market

/-!
If one selector is assigned the private last position, every tester at a
low slot in her channel must have named her own selected man. Conversely,
exact filling can be arranged independently by a permutation per channel.
-/
noncomputable section
open scoped Classical
namespace Bottom.Layout
variable {I C P : Type} (g : Layout I C P) (l : g.Low)

def eligible (a : I → P) (c : C) (t : g.Test c) : Prop :=
  t.1.2 = a (g.owner c t.1.1)

theorem selector_partner {f : g.Person ≃ g.Person} (hf : g.Stable l f) (i : I) :
    ∃ p, f (.inl (i,p)) = .inl (i,g.special) := by
  obtain ⟨x,hx⟩ := f.surjective (.inl (i,g.special))
  have hp := (hf.1 x).1
  rw [hx] at hp
  rcases x with ⟨j,p⟩ | ⟨c,t⟩
  · have he : j = i := by
      by_contra he
      simp [mr,man,woman,mBase,he] at hp
    exact ⟨p,he ▸ hx⟩
  · simp [mr,man,woman,mBase] at hp

theorem slot_partner {f : g.Person ≃ g.Person} (hf : g.Stable l f) (c : C) (t : g.Test c) :
    ∃ s, f (.inr ⟨c,t⟩) = .inr ⟨c,s⟩ := by
  have hp := (hf.1 (.inr ⟨c,t⟩)).1
  cases he : f (.inr ⟨c,t⟩) with
  | inl y => rcases y with ⟨i,p⟩; simp [he,mr,man,woman,mBase] at hp
  | inr y =>
    rcases y with ⟨d,s⟩
    have hcd : c = d := by
      by_contra h
      simp [he,mr,man,woman,mBase,h] at hp
    subst d
    exact ⟨s,rfl⟩

theorem low_must_name {f : g.Person ≃ g.Person} (hf : g.Stable l f)
    (a : I → P) (ha : ∀ i, f (.inl (i,a i)) = .inl (i,g.special))
    (c : C) (t s : g.Test c) (hl : l c t = true)
    (hs : f (.inr ⟨c,t⟩) = .inr ⟨c,s⟩) :
    g.eligible a c s := by
  let i := g.owner c s.1.1
  have b := hf.2 (.inl (i,a i)) (.inr ⟨c,t⟩)
  rw [ha,hs] at b
  by_contra h
  unfold eligible at h
  simp [mr,wr,man,woman,mBase,wBase,named,hl,i,h] at b

theorem capacity_necessary [Fintype P] (hf : g.HasPerfect l) :
    ∃ a : I → P, ∀ c,
      Fintype.card {t : g.Test c // l c t = true} ≤
        Fintype.card {s : g.Test c // g.eligible a c s} := by
  obtain ⟨f,hf⟩ := hf
  choose a ha using g.selector_partner l hf
  refine ⟨a,fun c => ?_⟩
  choose u hu using g.slot_partner l hf c
  let v : {t : g.Test c // l c t = true} → {s : g.Test c // g.eligible a c s} :=
    fun t => ⟨u t.val, g.low_must_name l hf a ha c t.val (u t.val) t.property (hu t.val)⟩
  refine Fintype.card_le_of_injective v ?_
  intro t w h
  have he : u t.val = u w.val := congrArg Subtype.val h
  have hf' : (Sum.inr ⟨c,t.val⟩ : g.Person) = Sum.inr ⟨c,w.val⟩ := by
    apply f.injective
    rw [hu,hu,he]
  apply Subtype.ext
  simpa using hf'

theorem permute {α : Type} [Fintype α] (p q : α → Prop)
    [DecidablePred p] [DecidablePred q]
    (h : Fintype.card {a // p a} = Fintype.card {a // q a}) :
    ∃ u : α ≃ α, ∀ a, p a → q (u a) := by
  let e := Fintype.equivOfCardEq h
  let w : {a // ¬p a} ≃ {a // ¬q a} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,h])
  refine ⟨Equiv.subtypeCongr e w,fun a ha => ?_⟩
  simp only [Equiv.subtypeCongr,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos ha]
  exact (e ⟨a,ha⟩).property

def arrange (a : I → P) (u : ∀ c, g.Test c ≃ g.Test c) : g.Person ≃ g.Person :=
  Equiv.sumCongr ((Equiv.refl I).prodShear (fun i => Equiv.swap (a i) g.special))
    (Equiv.sigmaCongrRight u)

theorem arrange_private (a : I → P) (u : ∀ c, g.Test c ≃ g.Test c) (i : I) (p : P) :
    g.arrange a u (.inl (i,p)) = .inl (i,Equiv.swap (a i) g.special p) := rfl

theorem arrange_test (a : I → P) (u : ∀ c, g.Test c ≃ g.Test c) (c : C) (t : g.Test c) :
    g.arrange a u (.inr ⟨c,t⟩) = .inr ⟨c,u c t⟩ := rfl

theorem arranged_stable (a : I → P) (u : ∀ c, g.Test c ≃ g.Test c)
    (hu : ∀ c t, l c t = true → g.eligible a c (u c t)) :
    g.Stable l (g.arrange a u) := by
  constructor
  · rintro (⟨i,p⟩ | ⟨c,t⟩)
    · rw [← g.reciprocal]
      simp [arrange_private,mr,man,woman,mBase]
      split <;> decide
    · rw [← g.reciprocal]
      simp [arrange_test,mr,man,woman,mBase]
  · rintro (⟨i,p⟩ | ⟨c,t⟩) (⟨j,q⟩ | ⟨d,s⟩)
    · intro _
      simp [arrange_private,wr,man,woman,wBase,named]
      split <;> decide
    · by_cases hi : i = g.owner d (u d s).1.1
      · subst i
        by_cases hq : p = a (g.owner d (u d s).1.1)
        · subst p
          by_cases hl : l d s = true
          · have hn := hu d s hl
            unfold eligible at hn
            simp [arrange_private,arrange_test,mr,wr,man,woman,mBase,wBase,named,hl,hn]
          · simp [arrange_private,arrange_test,mr,wr,man,woman,mBase,wBase,named,hl]
            split <;> decide
        · simp [arrange_private,arrange_test,mr,man,woman,mBase,
                Equiv.swap_apply_eq_iff,hq]
      · simp [arrange_private,arrange_test,mr,man,woman,mBase,hi]
    · simp [arrange_private,arrange_test,mr,man,woman,mBase]
    · simp [arrange_test,mr,man,woman,mBase]
      split <;> simp

theorem capacity_sufficient [Fintype P] (a : I → P)
    (h : ∀ c, Fintype.card {t : g.Test c // l c t = true} =
      Fintype.card {s : g.Test c // g.eligible a c s}) :
    g.HasPerfect l := by
  choose u hu using fun c => permute (fun t => l c t = true) (g.eligible a c) (h c)
  exact ⟨g.arrange a u,g.arranged_stable l a u hu⟩
end Bottom.Layout
