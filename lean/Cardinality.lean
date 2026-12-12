import Market

/-! Partial matching semantics, including unmatched agents. The cardinality
threshold is the actual number of agents on a side, not a proxy for it. -/
noncomputable section
open scoped Classical
namespace Bottom.Layout
variable {I C P : Type} (g : Layout I C P) (l : g.Low)

def Feasible (m w : g.Person → Option g.Person) : Prop :=
  (∀ x y, m x = some y ↔ w y = some x) ∧
  (∀ x y, m x = some y → 0 < g.mr l x y ∧ 0 < g.wr l x y) ∧
  ∀ x y, (m x).elim 0 (g.mr l x) < g.mr l x y →
    g.wr l x y ≤ (w y).elim 0 (fun z => g.wr l z y)

variable [Fintype I] [Fintype C] [Fintype P]

def Threshold (n : ℕ) : Prop :=
  ∃ m w, g.Feasible l m w ∧ n ≤ (Finset.univ.filter (fun x => ∃ y, m x = some y)).card

theorem full_threshold :
    g.Threshold l (Fintype.card g.Person) ↔ g.HasPerfect l := by
  constructor
  · rintro ⟨m,w,⟨pair,ok,blk⟩,size⟩
    have eq : (Finset.univ.filter (fun x => ∃ y, m x = some y)).card =
        (Finset.univ : Finset g.Person).card := by
      exact le_antisymm (Finset.card_filter_le _ _) (by simpa using size)
    have h (x : g.Person) : ∃ y, m x = some y :=
      Finset.card_filter_eq_iff.mp eq x (Finset.mem_univ x)
    choose f hf using h
    have hw (x) : w (f x) = some x := (pair x _).mp (hf x)
    have inj : Function.Injective f := by
      intro x z he
      have s := hw x
      rw [he,hw] at s
      exact (Option.some.inj s).symm
    let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
    refine ⟨e,fun x => ok x _ (hf x),?_⟩
    intro x z
    have k := blk x (f z)
    rw [hf,hw] at k
    exact k
  · rintro ⟨f,hf⟩
    refine ⟨fun x => some (f x),fun y => some (f.symm y),?_,?_⟩
    · refine ⟨?_,?_,?_⟩
      · intro x y
        simp only [Option.some.injEq]
        exact f.eq_symm_apply.symm.trans eq_comm
      · intro x y h
        have he : f x = y := Option.some.inj h
        subst y
        exact hf.1 x
      · intro x y
        obtain ⟨z,rfl⟩ := f.surjective y
        simpa only [Option.elim, f.symm_apply_apply] using hf.2 x z
    · simp
end Bottom.Layout
