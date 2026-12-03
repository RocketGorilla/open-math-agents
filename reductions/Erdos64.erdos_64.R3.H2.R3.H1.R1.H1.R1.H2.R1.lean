import OMAReductions.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H1_R1
import Mathlib

/-!
# Structural Reduction of 2-Connected Non-Cubic Independent-High-Degree Counterexamples to Erdős #64

Reduces `OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H1_R1.H2` (2-connected graphs with `δ(G) ≥ 3`,
`∃ v, 4 ≤ G.degree v`, and every edge touching a degree-3 vertex, so `V_{≥ 4}` is independent)
by proving unconditional structural theorems for any counterexample with no cycle of length
`2 ^ k` (`k ≥ 2`), and splitting cleanly into the triangle-free (`girth ≥ 5`) and
triangle-containing regimes:

1. **No 4-cycle and no 8-cycle** (`∀ v (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8`).
2. **At most one common neighbor for every distinct pair** (`∀ u v, u ≠ v → (N(u) ∩ N(v)).card ≤ 1`).
3. **Every high-degree vertex has all neighbors of degree 3** (`∀ v, 4 ≤ d(v) → ∀ u ∈ N(v), d(u) = 3`).
4. **Neighborhood of every vertex induces a matching (max degree `≤ 1`)**:
   if `a, b, c ∈ N(v)` satisfy `G.Adj a b ∧ G.Adj b c` with `a ≠ c`, then `v - a - b - c - v`
   is a 4-cycle!
5. **Sharp order lower bounds from distance-2 expansion around any `v` with `4 ≤ d(v)`**:
   - In general (`H2`), every `u ∈ N(v)` has `d(u) = 3`, `v ∈ N(u)`, and at most 1 neighbor inside
     `N(v)` (by the matching lemma), hence at least 1 neighbor outside `insert v (N(v))`; all these
     external neighbors are pairwise distinct (`|N(u_1) ∩ N(u_2)| ≤ 1`), yielding
     `2 * d(v) + 1 ≤ Fintype.card V` (and in particular `9 ≤ Fintype.card V`).
   - In the triangle-free case (`H1`), every `u ∈ N(v)` has 2 external neighbors outside
     `insert v (N(v))`, all pairwise disjoint across `u ∈ N(v)`, yielding
     `3 * d(v) + 1 ≤ Fintype.card V` (and in particular `13 ≤ Fintype.card V`).
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H1_R1_H2_R1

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

private lemma nbhd_matching {V : Type} (G : SimpleGraph V)
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4)
    {v a b c : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : G.Adj a b) (hbc : G.Adj b c) : a = c := by
  by_contra hac
  exact no_four_cycle_pts G hno4 hva hab hbc hvc.symm (G.ne_of_adj hvb) hac

private lemma card_ge_two_mul_add_one {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hedge : ∀ a b : V, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4)
    {v : V} (hv4 : 4 ≤ G.degree v) :
    2 * G.degree v + 1 ≤ Fintype.card V := by
  classical
  let N := G.neighborFinset v
  let C := insert v N
  have hvN : v ∉ N := fun h => G.loopless.irrefl v ((G.mem_neighborFinset v v).mp h)
  have hCcard : C.card = G.degree v + 1 := by
    dsimp [C, N]; rw [card_insert_of_notMem hvN, G.card_neighborFinset_eq_degree]
  let f : V → Finset V := fun u => G.neighborFinset u \ C
  have hf_ge : ∀ u ∈ N, 1 ≤ (f u).card := by
    intro u hu
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    have hdu : G.degree u = 3 := by
      rcases hedge v u hvu with h | h
      · omega
      · exact h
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
    (hedge : ∀ a b : V, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hcf : G.CliqueFree 3)
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4)
    {v : V} (hv4 : 4 ≤ G.degree v) :
    3 * G.degree v + 1 ≤ Fintype.card V := by
  classical
  let N := G.neighborFinset v
  let C := insert v N
  have hvN : v ∉ N := fun h => G.loopless.irrefl v ((G.mem_neighborFinset v v).mp h)
  have hCcard : C.card = G.degree v + 1 := by
    dsimp [C, N]; rw [card_insert_of_notMem hvN, G.card_neighborFinset_eq_degree]
  let f : V → Finset V := fun u => (G.neighborFinset u).erase v
  have hf_card : ∀ u ∈ N, (f u).card = 2 := by
    intro u hu
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    have hdu : G.degree u = 3 := by
      rcases hedge v u hvu with h | h
      · omega
      · exact h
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

/-- Triangle-free 2-connected non-cubic graphs with independent `V_{≥ 4}` (`girth ≥ 5`,
`3 * d(v) + 1 ≤ |V|` for every `d(v) ≥ 4`, hence `13 ≤ |V|`, `|N(u) ∩ N(v)| ≤ 1`,
no 4-cycle or 8-cycle). -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∃ v, 4 ≤ G.degree v) →
    G.CliqueFree 3 →
    13 ≤ Fintype.card V →
    (∀ v, 4 ≤ G.degree v → 3 * G.degree v + 1 ≤ Fintype.card V) →
    (∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- 2-connected non-cubic graphs containing a triangle with independent `V_{≥ 4}`
(`2 * d(v) + 1 ≤ |V|` for every `d(v) ≥ 4`, hence `9 ≤ |V|`, matching neighborhoods,
`|N(u) ∩ N(v)| ≤ 1`, no 4-cycle or 8-cycle). -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∃ v, 4 ≤ G.degree v) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    9 ≤ Fintype.card V →
    (∀ v, 4 ≤ G.degree v → 2 * G.degree v + 1 ≤ Fintype.card V) →
    (∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1) →
    (∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c → G.Adj a b → G.Adj b c → a = c) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H1_R1.H2 := by
  intro htf htri V G _ _ hmin hcut hedge hex4
  by_contra hno
  have hno48 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8 := by
    intro v c hc
    constructor
    · intro h4; exact hno ⟨2, v, c, by omega, hc, h4⟩
    · intro h8; exact hno ⟨3, v, c, by omega, hc, h8⟩
  have hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 := fun v c hc => (hno48 v c hc).1
  have hcomm : ∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 :=
    fun u v huv => common_nbhd_le_one G hno4 huv
  obtain ⟨v0, hv0⟩ := hex4
  by_cases ht : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · have h2d : ∀ v, 4 ≤ G.degree v → 2 * G.degree v + 1 ≤ Fintype.card V :=
      fun v hv => card_ge_two_mul_add_one G hedge hno4 hv
    have h9 : 9 ≤ Fintype.card V := by have := h2d v0 hv0; omega
    have hmatch : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c → G.Adj a b → G.Adj b c → a = c :=
      fun v a b c hva hvb hvc hab hbc => nbhd_matching G hno4 hva hvb hvc hab hbc
    exact hno (htri V G hmin hcut hedge ⟨v0, hv0⟩ ht h9 h2d hcomm hmatch hno48)
  · have hcf : G.CliqueFree 3 := by
      intro s hs
      obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
      exact ht ⟨a, b, c, hab, hbc, hac.symm⟩
    have h3d : ∀ v, 4 ≤ G.degree v → 3 * G.degree v + 1 ≤ Fintype.card V :=
      fun v hv => card_ge_three_mul_add_one G hedge hcf hno4 hv
    have h13 : 13 ≤ Fintype.card V := by have := h3d v0 hv0; omega
    exact hno (htf V G hmin hcut hedge ⟨v0, hv0⟩ hcf h13 h3d hcomm hno48)

end OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H1_R1_H2_R1
