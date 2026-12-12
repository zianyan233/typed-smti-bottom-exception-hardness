import Clique

noncomputable section
open scoped Classical
namespace Bottom
namespace Layout
variable {I C P : Type} (g : Layout I C P) (l : g.Low)

/-- The two sides use the same label set, not the same individuals. For
each label the man and the woman of that label are mutually acceptable. -/
theorem nonempty_lists (x : g.Person) : 0 < g.mr l x x ∧ 0 < g.wr l x x := by
  rw [← g.reciprocal]
  rcases x with ⟨i,p⟩ | ⟨c,t⟩ <;> simp [mr,mBase,man,woman]
  split <;> decide

/-- The base list of each man is entirely determined by the two types.
Each woman's list has at most one replacement out of the base order. -/
theorem base_and_exception (x y : g.Person) :
    g.mr l x y = g.mBase (g.man l x) (g.woman y) ∧
    ((g.named y = some x ∧ g.wBase (g.man l x) (g.woman y) = 3 ∧ g.wr l x y = 1) ∨
     (g.named y ≠ some x ∧ g.wr l x y = g.wBase (g.man l x) (g.woman y))) := by
  refine ⟨rfl,?_⟩
  by_cases h : g.named y = some x
  · exact Or.inl ⟨h,g.previous l x y h,by simp [wr,h]⟩
  · exact Or.inr ⟨h,by simp [wr,h]⟩
end Layout
namespace Source
variable {M k : ℕ} (G : Source M)
theorem populated_slots (l : (G.system k).market.Low) (hl : (G.system k).quota l)
    (c : Channel k) (b : Bool) : ∃ t, l c t = b := by
  have ht := ((G.system k).test_bounds (many G) c).1
  have he := hl c
  have hm := G.left.isLt
  cases b with
  | true =>
    have hn : 0 < Fintype.card {t // l c t = true} := by omega
    obtain ⟨a,ha⟩ := Fintype.card_pos_iff.mp hn
    exact ⟨a,ha⟩
  | false =>
    have hn : 0 < Fintype.card {t // ¬l c t = true} := by
      rw [Fintype.card_subtype_compl]
      omega
    obtain ⟨a,ha⟩ := Fintype.card_pos_iff.mp hn
    exact ⟨a,by simpa using ha⟩

theorem male_types (l : (G.system k).market.Low) (hl : (G.system k).quota l) :
    Function.Surjective ((G.system k).market.man l) := by
  rintro (i | ⟨c,b⟩)
  · exact ⟨.inl (i,(G.system k).special),rfl⟩
  · obtain ⟨t,ht⟩ := G.populated_slots l hl c b
    exact ⟨.inr ⟨c,t⟩,by simp [Layout.man,ht]⟩

theorem female_types (k : ℕ) :
    Function.Surjective (G.system k).market.woman := by
  rintro (⟨i,b⟩ | ⟨c,b⟩)
  · cases b
    · exact ⟨.inl (i,G.left,G.right,true),by simp [Layout.woman,System.market,system]⟩
    · exact ⟨.inl (i,(G.system k).special),by simp [Layout.woman,System.market]⟩
  · let p := (G.system k).special
    have h := ((G.system k).weight_bounds c b p).1
    have hm := G.left.isLt
    exact ⟨.inr ⟨c,⟨(b,p),⟨0,lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le _) hm) h⟩⟩⟩,rfl⟩
end Source
end Bottom
