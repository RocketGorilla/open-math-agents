import OMAReductions.R_Erdos64_erdos_64_R3_H2_R2_H2_R1
import Mathlib

/-!
# Structural Reduction of One-Degree-2 Non-Cubic Counterexamples to Erdős Problem #64

Reduces `OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1.H2` (2-connected graphs with one degree-2
vertex `r` whose neighbors have degree 3, every other vertex of degree `≥ 3`, independent
`V_{≥ 4}`, and `∃ x ≠ r, 4 ≤ G.degree x`) by proving unconditional structural obstructions
for any counterexample with no cycle of length `2 ^ k` (`k ≥ 2`), and splitting cleanly into
the triangle-free (`girth ≥ 5`) and triangle-containing regimes:

1. **No 4-cycle and no 8-cycle** (`∀ v (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8`).
2. **At most one common neighbor for every distinct pair** (`∀ u v, u ≠ v → (N(u) ∩ N(v)).card ≤ 1`).
3. **Every high-degree vertex has all neighbors of degree 3**: since every neighbor of `r` has
   degree 3, no vertex `v` with `4 ≤ d(v)` is adjacent to `r`; combined with `V_{≥ 4}` independent
   and `∀ x ≠ r, 3 ≤ d(x)`, every `u ∈ N(v)` satisfies `d(u) = 3`.
4. **Sharp distance-2 order lower bounds**:
   - In general (`H2`): `2 * d(v) + 1 ≤ Fintype.card V` for all `4 ≤ d(v)`, hence `9 ≤ |V|`,
     and every neighborhood induces a matching.
   - In the triangle-free case (`H1`): `3 * d(v) + 1 ≤ Fintype.card V` for all `4 ≤ d(v)`,
     hence `13 ≤ |V|`.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

private lemma no_four_cycle_pts {V : Type} (G : SimpleGraph V)
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4)
    {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_cd : c ≠ d := G.ne_of_adj hcd
  have hne_da : d ≠ a := G.ne_of_adj hda
  let w : G.Walk a a :=
    Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))
  have hcyc : w.IsCycle := by
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · simp only [w, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, Sym2.eq_iff, List.nodup_nil, and_true,
        not_false_eq_true]
      have hba : b ≠ a := hne_ab.symm
      have hcb : c ≠ b := hne_bc.symm
      have hdc : d ≠ c := hne_cd.symm
      have had : a ≠ d := hne_da.symm
      have hca : c ≠ a := hac.symm
      have hdb : d ≠ b := hbd.symm
      tauto
    · simp [w]
    · simp only [w, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
        not_false_eq_true]
      exact ⟨⟨hne_bc, hbd, hne_ab.symm⟩, ⟨hne_cd, hac.symm⟩, hne_da⟩
  exact hno4 a w hcyc rfl

private lemma common_nbhd_le_one {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4)
    {u v : V} (huv : u ≠ v) :
    (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 := by
  by_contra hgt
  have h2 : 1 < (G.neighborFinset u ∩ G.neighborFinset v).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h2
  have hua : G.Adj u a := (G.mem_neighborFinset u a).mp (mem_inter.mp ha).1
  have hva : G.Adj v a := (G.mem_neighborFinset v a).mp (mem_inter.mp ha).2
  have hub : G.Adj u b := (G.mem_neighborFinset u b).mp (mem_inter.mp hb).1
  have hvb : G.Adj v b := (G.mem_neighborFinset v b).mp (mem_inter.mp hb).2
  exact no_four_cycle_pts G hno4 hua hva.symm hvb hub.symm huv hab

private lemma high_deg_nbhd_deg3 {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (r : V) (hmin : ∀ x, x ≠ r → 3 ≤ G.degree x)
    (hedge : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3)
    (hnbr : ∀ x, G.Adj r x → G.degree x = 3)
    {v u : V} (hv4 : 4 ≤ G.degree v) (hvu : G.Adj v u) : G.degree u = 3 := by
  have hur : u ≠ r := by
    intro e; subst e
    have := hnbr v hvu.symm
    omega
  have hge := hmin u hur
  rcases hedge v u hvu with h | h <;> omega

private lemma card_ge_two_mul_add_one {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hnb3 : ∀ v u : V, 4 ≤ G.degree v → G.Adj v u → G.degree u = 3)
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4)
    {v : V} (hv4 : 4 ≤ G.degree v) :
    2 * G.degree v + 1 ≤ Fintype.card V := by
  let N := G.neighborFinset v
  let C := insert v N
  have hvN : v ∉ N := fun h => G.loopless.irrefl v ((G.mem_neighborFinset v v).mp h)
  have hCcard : C.card = G.degree v + 1 := by
    dsimp [C, N]; rw [card_insert_of_notMem hvN, G.card_neighborFinset_eq_degree]
  let f : V → Finset V := fun u => G.neighborFinset u \ C
  have hf_ge : ∀ u ∈ N, 1 ≤ (f u).card := by
    intro u hu
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    have hdu : G.degree u = 3 := hnb3 v u hv4 hvu
    have hinter_le : (G.neighborFinset u ∩ C).card ≤ 2 := by
      have heq : G.neighborFinset u ∩ C = insert v (G.neighborFinset u ∩ N) := by
        ext z
        simp only [C, mem_inter, mem_insert]
        constructor
        · rintro ⟨hzu, rfl | hzN⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hzu, hzN⟩
        · rintro (rfl | ⟨hzu, hzN⟩)
          · exact ⟨(G.mem_neighborFinset u z).mpr hvu.symm, Or.inl rfl⟩
          · exact ⟨hzu, Or.inr hzN⟩
      rw [heq]
      have h1 : (G.neighborFinset u ∩ N).card ≤ 1 := by
        dsimp [N]
        exact common_nbhd_le_one G hno4 (G.ne_of_adj hvu.symm)
      have := card_insert_le v (G.neighborFinset u ∩ N)
      omega
    have hsd : (f u).card = G.degree u - (G.neighborFinset u ∩ C).card := by
      dsimp [f]; rw [card_sdiff, inter_comm, G.card_neighborFinset_eq_degree]
    rw [hdu] at hsd
    omega
  have hf_disj : Set.PairwiseDisjoint (↑N : Set V) f := by
    intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro w hwx hwy
    have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp (mem_sdiff.mp hwx).1
    have hyw : G.Adj y w := (G.mem_neighborFinset y w).mp (mem_sdiff.mp hwy).1
    have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp hx
    have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp hy
    have hvw : v ≠ w := fun e => (mem_sdiff.mp hwx).2 (e ▸ mem_insert_self v N)
    exact no_four_cycle_pts G hno4 hvx hxw hyw.symm hvy.symm hvw hxy
  have hbi_sub : N.biUnion f ⊆ Cᶜ := by
    rw [biUnion_subset]
    intro u _ w hw
    exact mem_compl.mpr (mem_sdiff.mp hw).2
  have hbi_ge : G.degree v ≤ (N.biUnion f).card := by
    rw [card_biUnion hf_disj]
    calc G.degree v = N.card := (G.card_neighborFinset_eq_degree v).symm
      _ = ∑ _u ∈ N, (1 : ℕ) := by simp
      _ ≤ ∑ u ∈ N, (f u).card := sum_le_sum hf_ge
  have hCc_ge : G.degree v ≤ Cᶜ.card := hbi_ge.trans (card_le_card hbi_sub)
  have hCc_eq : Cᶜ.card = Fintype.card V - C.card := card_compl C
  have hCle : C.card ≤ Fintype.card V := card_le_univ C
  omega

private lemma card_ge_three_mul_add_one {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hnb3 : ∀ v u : V, 4 ≤ G.degree v → G.Adj v u → G.degree u = 3)
    (hcf : G.CliqueFree 3)
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4)
    {v : V} (hv4 : 4 ≤ G.degree v) :
    3 * G.degree v + 1 ≤ Fintype.card V := by
  let N := G.neighborFinset v
  let C := insert v N
  have hvN : v ∉ N := fun h => G.loopless.irrefl v ((G.mem_neighborFinset v v).mp h)
  have hCcard : C.card = G.degree v + 1 := by
    dsimp [C, N]; rw [card_insert_of_notMem hvN, G.card_neighborFinset_eq_degree]
  let f : V → Finset V := fun u => (G.neighborFinset u).erase v
  have hf_card : ∀ u ∈ N, (f u).card = 2 := by
    intro u hu
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    have hdu : G.degree u = 3 := hnb3 v u hv4 hvu
    dsimp [f]
    rw [card_erase_of_mem ((G.mem_neighborFinset u v).mpr hvu.symm),
      G.card_neighborFinset_eq_degree, hdu]
  have hf_sub : ∀ u ∈ N, f u ⊆ Cᶜ := by
    intro u hu w hw
    have hwne : w ≠ v := (mem_erase.mp hw).1
    have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (mem_of_mem_erase hw)
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    rw [mem_compl]
    intro hwC
    simp only [C, mem_insert] at hwC
    rcases hwC with rfl | hwN
    · exact hwne rfl
    · exact hcf _ (is3Clique_triple_iff.mpr ⟨hvu, (G.mem_neighborFinset v w).mp hwN, huw⟩)
  have hf_disj : Set.PairwiseDisjoint (↑N : Set V) f := by
    intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro w hwx hwy
    have hwne : w ≠ v := (mem_erase.mp hwx).1
    have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp (mem_of_mem_erase hwx)
    have hyw : G.Adj y w := (G.mem_neighborFinset y w).mp (mem_of_mem_erase hwy)
    have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp hx
    have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp hy
    exact no_four_cycle_pts G hno4 hvx hxw hyw.symm hvy.symm hwne.symm hxy
  have hbi_sub : N.biUnion f ⊆ Cᶜ := biUnion_subset.mpr hf_sub
  have hbi_card : (N.biUnion f).card = 2 * G.degree v := by
    rw [card_biUnion hf_disj]
    calc ∑ u ∈ N, (f u).card
        = ∑ _u ∈ N, (2 : ℕ) := sum_congr rfl hf_card
      _ = 2 * G.degree v := by rw [sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree]; ring
  have hCc_ge : 2 * G.degree v ≤ Cᶜ.card := by
    rw [← hbi_card]; exact card_le_card hbi_sub
  have hCc_eq : Cᶜ.card = Fintype.card V - C.card := card_compl C
  have hCle : C.card ≤ Fintype.card V := card_le_univ C
  omega

/-- Triangle-free 2-connected one-degree-2 non-cubic graphs (`girth ≥ 5`, `13 ≤ |V|`,
`3 * d(v) + 1 ≤ |V|` for all `4 ≤ d(v)`, `|N(u) ∩ N(v)| ≤ 1`, no 4-cycle or 8-cycle). -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    G.degree r = 2 → (∀ x, x ≠ r → 3 ≤ G.degree x) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) →
    (∀ x, G.Adj r x → G.degree x = 3) →
    (∃ x, x ≠ r ∧ 4 ≤ G.degree x) →
    G.CliqueFree 3 → 13 ≤ Fintype.card V →
    (∀ v, 4 ≤ G.degree v → 3 * G.degree v + 1 ≤ Fintype.card V) →
    (∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Triangle-containing 2-connected one-degree-2 non-cubic graphs (`9 ≤ |V|`,
`2 * d(v) + 1 ≤ |V|` for all `4 ≤ d(v)`, `|N(u) ∩ N(v)| ≤ 1`, no 4-cycle or 8-cycle). -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    G.degree r = 2 → (∀ x, x ≠ r → 3 ≤ G.degree x) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) →
    (∀ x, G.Adj r x → G.degree x = 3) →
    (∃ x, x ≠ r ∧ 4 ≤ G.degree x) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) → 9 ≤ Fintype.card V →
    (∀ v, 4 ≤ G.degree v → 2 * G.degree v + 1 ≤ Fintype.card V) →
    (∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1.H2 := by
  intro htf htri V G _ _ r h2 hmin hcut hedge hnbr _ hex4
  by_contra hno
  have hno48 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8 := by
    intro v c hc
    constructor
    · intro h4; exact hno ⟨2, v, c, by omega, hc, h4⟩
    · intro h8; exact hno ⟨3, v, c, by omega, hc, h8⟩
  have hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 := fun v c hc => (hno48 v c hc).1
  have hcomm : ∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 :=
    fun u v huv => common_nbhd_le_one G hno4 huv
  have hnb3 : ∀ v u : V, 4 ≤ G.degree v → G.Adj v u → G.degree u = 3 :=
    fun v u hv4 hvu => high_deg_nbhd_deg3 G r hmin hedge hnbr hv4 hvu
  obtain ⟨v0, hv0r, hv0⟩ := hex4
  by_cases ht : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · have h2d : ∀ v, 4 ≤ G.degree v → 2 * G.degree v + 1 ≤ Fintype.card V :=
      fun v hv => card_ge_two_mul_add_one G hnb3 hno4 hv
    have h9 : 9 ≤ Fintype.card V := by have := h2d v0 hv0; omega
    exact hno (htri V G r h2 hmin hcut hedge hnbr ⟨v0, hv0r, hv0⟩ ht h9 h2d hcomm hno48)
  · have hcf : G.CliqueFree 3 := by
      intro s hs
      obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
      exact ht ⟨a, b, c, hab, hbc, hac.symm⟩
    have h3d : ∀ v, 4 ≤ G.degree v → 3 * G.degree v + 1 ≤ Fintype.card V :=
      fun v hv => card_ge_three_mul_add_one G hnb3 hcf hno4 hv
    have h13 : 13 ≤ Fintype.card V := by have := h3d v0 hv0; omega
    exact hno (htf V G r h2 hmin hcut hedge hnbr ⟨v0, hv0r, hv0⟩ hcf h13 h3d hcomm hno48)

end OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H2_R1
