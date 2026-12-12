import Padding
import Coverage
import Cardinality

/-!
A concrete parameter- and size-controlled reduction. The W[1]-hardness of
parameterized Clique, and the time to write the lists, are external to this
finite combinatorial theorem.
-/
noncomputable section
open scoped Classical
namespace Bottom.Graph
variable {n k : ℕ} (G : Graph n)

theorem full_size_iff (hk : 3 ≤ k) (l : (G.padded.system k).market.Low)
    (hl : (G.padded.system k).quota l) :
    (G.padded.system k).market.Threshold l
      (Fintype.card (G.padded.system k).market.Person) ↔ G.Clique k :=
  ((G.padded.system k).market.full_threshold l).trans
    ((G.padded.reduction k l hl).trans (G.padded_iff hk))

/-- Any assignment of the low slot labels that obeys the counts works.
No distinguished edge is required in the input graph. -/
theorem reduction (hk : 3 ≤ k) :
    let s := G.padded.system k
    let g := s.market
    (∃ l, s.quota l) ∧
    Fintype.card (Layout.MT (Source.Idx k) (Source.Channel k)) +
      Fintype.card (Layout.WT (Source.Idx k) (Source.Channel k)) = 19*k^2 ∧
    Fintype.card g.Person ≤ (2*(n+2)^2 + 32*(n+2)^3)*k^2 ∧
    ∀ l, s.quota l →
      Function.Surjective (g.man l) ∧ Function.Surjective g.woman ∧
      (∀ x, 0 < g.mr l x x ∧ 0 < g.wr l x x) ∧
      (∀ x y, 0 < g.mr l x y ↔ 0 < g.wr l x y) ∧
      (∀ x y, g.named y = some x → g.wBase (g.man l x) (g.woman y) = 3) ∧
      (∀ x y z, g.named y = some x → x ≠ z → 0 < g.wr l z y →
          g.wr l x y = 1 ∧ g.wr l x y < g.wr l z y) ∧
      (g.HasPerfect l ↔ G.Clique k) ∧
      (g.Threshold l (Fintype.card g.Person) ↔ G.Clique k) := by
  let g := (G.padded.system k).market
  refine ⟨(G.padded.certified_market k).1,Source.type_count k,G.padded.size_bound k,?_⟩
  intro l hl
  exact ⟨G.padded.male_types l hl,G.padded.female_types k,g.nonempty_lists l,
    g.reciprocal l,g.previous l,g.strict_last l,
    (G.padded.reduction k l hl).trans (G.padded_iff hk),G.full_size_iff hk l hl⟩
end Bottom.Graph
