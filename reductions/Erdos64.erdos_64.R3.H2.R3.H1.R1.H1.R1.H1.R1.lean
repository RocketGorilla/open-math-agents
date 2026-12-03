import OMAReductions.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H1_R1
import Mathlib

/-!
# Structural Reduction of 2-Connected Cubic Counterexamples to Erdős Problem #64

Reduces `OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H1_R1.H1` (2-connected cubic graphs of even order)
by proving unconditional structural obstructions for any counterexample with no cycle of
length `2 ^ k` (`k ≥ 2`), and splitting cleanly into the triangle-free (`girth ≥ 5`) and
triangle-containing regimes:

1. **No 4-cycle and no 8-cycle** (`∀ v (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8`).
2. **At most one common neighbor for every distinct pair** (`∀ u v, u ≠ v → (N(u) ∩ N(v)).card ≤ 1`):
   any two common neighbors of `u ≠ v` form an explicit 4-cycle.
3. **All triangles are pairwise vertex-disjoint** (`triangles_disjoint`): in a `C_4`-free cubic
   graph, every vertex lies in at most one triangle.
4. **At most one edge between any two distinct triangles** (`at_most_one_edge_between_triangles`):
   two edges between vertex-disjoint triangles yield a 4-cycle.
5. **Sharp order lower bound `10 ≤ Fintype.card V`**:
   - If `G` is triangle-free, the neighborhoods of a vertex's three neighbors outside the closed
     neighborhood are pairwise disjoint of size 2 each, giving `|V| ≥ 1 + 3 + 6 = 10`.
   - If `G` contains a triangle `{v, a, b}`, the three external neighbors `{c, d, e}` are pairwise
     distinct and independent (any edge creates a 4-cycle); `|V| = 6` forces edges among `{c, d, e}`,
     and `|V| = 8` leaves 2 remaining vertices adjacent to all three of `c, d, e`, creating a 4-cycle.

The reduction partitions cleanly into:
- `H1`: triangle-free (`G.CliqueFree 3`, hence girth `≥ 5`), `10 ≤ |V|`, `2 ∣ |V|`, `|N(u) ∩ N(v)| ≤ 1`,
  `C_4`-free, `C_8`-free.
- `H2`: contains a triangle (`∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a`), `10 ≤ |V|`, `2 ∣ |V|`,
  `|N(u) ∩ N(v)| ≤ 1`, vertex-disjoint triangles, at most one edge between triangles, `C_4`-free, `C_8`-free.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H1_R1_H1_R1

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

private lemma triangles_disjoint {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v = 3)
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4)
    {u v w x y : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hux : G.Adj u x) (hxy : G.Adj x y) (hyu : G.Adj y u) :
    ({v, w} : Finset V) = {x, y} := by
  classical
  have hsub : ({v, w} : Finset V) ∪ {x, y} ⊆ G.neighborFinset u := by
    intro z hz
    simp only [mem_union, mem_insert, mem_singleton] at hz
    rcases hz with (h1 | h2) | (h3 | h4)
    · rw [h1]; exact (G.mem_neighborFinset u v).mpr huv
    · rw [h2]; exact (G.mem_neighborFinset u w).mpr hwu.symm
    · rw [h3]; exact (G.mem_neighborFinset u x).mpr hux
    · rw [h4]; exact (G.mem_neighborFinset u y).mpr hyu.symm
  have hvw_ne : v ≠ w := G.ne_of_adj hvw
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  have hcard_le : (({v, w} : Finset V) ∪ {x, y}).card ≤ 3 := by
    calc (({v, w} : Finset V) ∪ {x, y}).card ≤ (G.neighborFinset u).card := card_le_card hsub
      _ = G.degree u := G.card_neighborFinset_eq_degree u
      _ = 3 := hdeg u
  have h1 : ({v, w} : Finset V).card = 2 := card_pair hvw_ne
  have h2 : ({x, y} : Finset V).card = 2 := card_pair hxy_ne
  have hinter : 1 ≤ (({v, w} : Finset V) ∩ {x, y}).card := by
    have := card_union_add_card_inter ({v, w} : Finset V) {x, y}
    omega
  obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (({v, w} : Finset V) ∩ {x, y}).card)
  have hz1 : z = v ∨ z = w := by simpa using (mem_inter.mp hz).1
  have hz2 : z = x ∨ z = y := by simpa using (mem_inter.mp hz).2
  have hsame : ∀ a b c : V, G.Adj u a → G.Adj a b → G.Adj b u →
      G.Adj a c → G.Adj c u → b = c := by
    intro a b c hua hab hbu hac hcu
    by_contra hbc
    have hle := common_nbhd_le_one G hno4 (G.ne_of_adj hua)
    have hsub2 : ({b, c} : Finset V) ⊆ G.neighborFinset u ∩ G.neighborFinset a := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with h1 | h2
      · rw [h1]; exact mem_inter.mpr ⟨(G.mem_neighborFinset u b).mpr hbu.symm,
          (G.mem_neighborFinset a b).mpr hab⟩
      · rw [h2]; exact mem_inter.mpr ⟨(G.mem_neighborFinset u c).mpr hcu.symm,
          (G.mem_neighborFinset a c).mpr hac⟩
    have hc2 : 2 ≤ (G.neighborFinset u ∩ G.neighborFinset a).card := by
      rw [← card_pair hbc]; exact card_le_card hsub2
    omega
  rcases hz1 with hzv | hzw <;> rcases hz2 with hzx | hzy
  · have hvx : v = x := hzv.symm.trans hzx
    subst hvx; have := hsame v w y huv hvw hwu hxy hyu; subst this; rfl
  · have hvy : v = y := hzv.symm.trans hzy
    subst hvy; have := hsame v w x huv hvw hwu hxy.symm hux.symm; subst this; exact pair_comm _ _
  · have hwx : w = x := hzw.symm.trans hzx
    subst hwx; have := hsame w v y hwu.symm hvw.symm huv.symm hxy hyu; subst this; exact pair_comm _ _
  · have hwy : w = y := hzw.symm.trans hzy
    subst hwy; have := hsame w v x hwu.symm hvw.symm huv.symm hxy.symm hux.symm; subst this; rfl

private lemma at_most_one_edge_between_triangles {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v = 3)
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4)
    {a1 a2 a3 b1 b2 b3 : V}
    (ha12 : G.Adj a1 a2) (ha23 : G.Adj a2 a3) (ha31 : G.Adj a3 a1)
    (hb12 : G.Adj b1 b2) (hb23 : G.Adj b2 b3) (hb31 : G.Adj b3 b1)
    (hdisj : Disjoint ({a1, a2, a3} : Finset V) {b1, b2, b3})
    {u1 u2 v1 v2 : V}
    (hu1 : u1 ∈ ({a1, a2, a3} : Finset V)) (hu2 : u2 ∈ ({a1, a2, a3} : Finset V))
    (hv1 : v1 ∈ ({b1, b2, b3} : Finset V)) (hv2 : v2 ∈ ({b1, b2, b3} : Finset V))
    (he1 : G.Adj u1 v1) (he2 : G.Adj u2 v2) :
    u1 = u2 ∧ v1 = v2 := by
  classical
  have hadjA : ∀ p ∈ ({a1, a2, a3} : Finset V), ∀ q ∈ ({a1, a2, a3} : Finset V), p ≠ q → G.Adj p q := by
    intro p hp q hq hpq
    simp only [mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first | exact (hpq rfl).elim | exact ha12 | exact ha12.symm | exact ha23 | exact ha23.symm | exact ha31 | exact ha31.symm
  have hadjB : ∀ p ∈ ({b1, b2, b3} : Finset V), ∀ q ∈ ({b1, b2, b3} : Finset V), p ≠ q → G.Adj p q := by
    intro p hp q hq hpq
    simp only [mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first | exact (hpq rfl).elim | exact hb12 | exact hb12.symm | exact hb23 | exact hb23.symm | exact hb31 | exact hb31.symm
  have huniqA : ∀ p ∈ ({a1, a2, a3} : Finset V), ∀ x y : V,
      x ∉ ({a1, a2, a3} : Finset V) → y ∉ ({a1, a2, a3} : Finset V) →
      G.Adj p x → G.Adj p y → x = y := by
    intro p hp x y hx hy hpx hpy
    by_contra hxy
    have h2 : (({a1, a2, a3} : Finset V).erase p).card = 2 := by
      have ha12_ne : a1 ≠ a2 := G.ne_of_adj ha12
      have ha23_ne : a2 ≠ a3 := G.ne_of_adj ha23
      have ha31_ne : a3 ≠ a1 := G.ne_of_adj ha31
      have hcard3 : ({a1, a2, a3} : Finset V).card = 3 := by
        rw [card_insert_of_notMem, card_pair ha23_ne]
        simp [ha12_ne, ha31_ne.symm]
      rw [card_erase_of_mem hp, hcard3]
    have hsub : (({a1, a2, a3} : Finset V).erase p) ∪ {x, y} ⊆ G.neighborFinset p := by
      intro z hz
      rcases mem_union.mp hz with hz1 | hz2
      · exact (G.mem_neighborFinset p z).mpr (hadjA p hp z (mem_of_mem_erase hz1) (mem_erase.mp hz1).1.symm)
      · rcases mem_insert.mp hz2 with h1 | h2
        · rw [h1]; exact (G.mem_neighborFinset p x).mpr hpx
        · rw [mem_singleton.mp h2]; exact (G.mem_neighborFinset p y).mpr hpy
    have hdj : Disjoint (({a1, a2, a3} : Finset V).erase p) {x, y} := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [mem_insert, mem_singleton] at hz2
      rcases hz2 with rfl | rfl
      · exact hx (mem_of_mem_erase hz1)
      · exact hy (mem_of_mem_erase hz1)
    have h4 : 4 ≤ (G.neighborFinset p).card := by
      calc 4 = (({a1, a2, a3} : Finset V).erase p).card + ({x, y} : Finset V).card := by
            rw [h2, card_pair hxy]
        _ = ((({a1, a2, a3} : Finset V).erase p) ∪ {x, y}).card := (card_union_of_disjoint hdj).symm
        _ ≤ (G.neighborFinset p).card := card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, hdeg p] at h4
    omega
  have huniqB : ∀ p ∈ ({b1, b2, b3} : Finset V), ∀ x y : V,
      x ∉ ({b1, b2, b3} : Finset V) → y ∉ ({b1, b2, b3} : Finset V) →
      G.Adj p x → G.Adj p y → x = y := by
    intro p hp x y hx hy hpx hpy
    by_contra hxy
    have h2 : (({b1, b2, b3} : Finset V).erase p).card = 2 := by
      have hb12_ne : b1 ≠ b2 := G.ne_of_adj hb12
      have hb23_ne : b2 ≠ b3 := G.ne_of_adj hb23
      have hb31_ne : b3 ≠ b1 := G.ne_of_adj hb31
      have hcard3 : ({b1, b2, b3} : Finset V).card = 3 := by
        rw [card_insert_of_notMem, card_pair hb23_ne]
        simp [hb12_ne, hb31_ne.symm]
      rw [card_erase_of_mem hp, hcard3]
    have hsub : (({b1, b2, b3} : Finset V).erase p) ∪ {x, y} ⊆ G.neighborFinset p := by
      intro z hz
      rcases mem_union.mp hz with hz1 | hz2
      · exact (G.mem_neighborFinset p z).mpr (hadjB p hp z (mem_of_mem_erase hz1) (mem_erase.mp hz1).1.symm)
      · rcases mem_insert.mp hz2 with h1 | h2
        · rw [h1]; exact (G.mem_neighborFinset p x).mpr hpx
        · rw [mem_singleton.mp h2]; exact (G.mem_neighborFinset p y).mpr hpy
    have hdj : Disjoint (({b1, b2, b3} : Finset V).erase p) {x, y} := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [mem_insert, mem_singleton] at hz2
      rcases hz2 with rfl | rfl
      · exact hx (mem_of_mem_erase hz1)
      · exact hy (mem_of_mem_erase hz1)
    have h4 : 4 ≤ (G.neighborFinset p).card := by
      calc 4 = (({b1, b2, b3} : Finset V).erase p).card + ({x, y} : Finset V).card := by
            rw [h2, card_pair hxy]
        _ = ((({b1, b2, b3} : Finset V).erase p) ∪ {x, y}).card := (card_union_of_disjoint hdj).symm
        _ ≤ (G.neighborFinset p).card := card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, hdeg p] at h4
    omega
  by_cases hu : u1 = u2
  · subst hu
    exact ⟨rfl, huniqA u1 hu1 v1 v2 (disjoint_right.mp hdisj hv1) (disjoint_right.mp hdisj hv2) he1 he2⟩
  · by_cases hv : v1 = v2
    · subst hv
      exact ⟨huniqB v1 hv1 u1 u2 (disjoint_left.mp hdisj hu1) (disjoint_left.mp hdisj hu2) he1.symm he2.symm, rfl⟩
    · exfalso
      have hu1v2 : u1 ≠ v2 := fun e => disjoint_left.mp hdisj hu1 (e ▸ hv2)
      have hu2v1 : u2 ≠ v1 := fun e => disjoint_left.mp hdisj hu2 (e ▸ hv1)
      exact no_four_cycle_pts G hno4 (hadjA u1 hu1 u2 hu2 hu) he2 (hadjB v2 hv2 v1 hv1 (Ne.symm hv)) he1.symm hu1v2 hu2v1

private lemma card_ge_ten_cubic {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hdeg : ∀ v : V, G.degree v = 3)
    (heven : 2 ∣ Fintype.card V)
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4) :
    10 ≤ Fintype.card V := by
  classical
  have hneV : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 : G.minDegree = 0 := by simp [SimpleGraph.minDegree]
    omega
  obtain ⟨v0⟩ := hneV
  by_cases htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · obtain ⟨a, b, c, hab, hbc, hca⟩ := htri
    have hne_ab : a ≠ b := G.ne_of_adj hab
    have hne_bc : b ≠ c := G.ne_of_adj hbc
    have hne_ca : c ≠ a := G.ne_of_adj hca
    let T : Finset V := {a, b, c}
    have hTcard : T.card = 3 := by
      dsimp [T]; rw [card_insert_of_notMem, card_pair hne_bc]; simp [hne_ab, hne_ca.symm]
    have hex_ext : ∀ x ∈ T, ∃ y ∉ T, G.Adj x y := by
      intro x hx
      have hsub_ne : ¬ G.neighborFinset x ⊆ T := by
        intro hsub
        have hlt : (G.neighborFinset x).card < T.card := by
          apply card_lt_card
          rw [ssubset_iff_subset_ne]
          exact ⟨hsub, fun e => G.loopless.irrefl x ((G.mem_neighborFinset x x).mp (e ▸ hx))⟩
        rw [G.card_neighborFinset_eq_degree, hdeg x, hTcard] at hlt
        omega
      obtain ⟨y, hyN, hyT⟩ := not_subset.mp hsub_ne
      exact ⟨y, hyT, (G.mem_neighborFinset x y).mp hyN⟩
    obtain ⟨da, hdaT, hada⟩ := hex_ext a (by simp [T])
    obtain ⟨db, hdbT, hbdb⟩ := hex_ext b (by simp [T])
    obtain ⟨dc, hdcT, hcdc⟩ := hex_ext c (by simp [T])
    have hno_cross : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∉ T, x ≠ y → G.Adj x z → ¬ G.Adj y z := by
      intro x hx y hy z hz hxy hxz hyz
      have hTadj : G.Adj x y := by
        simp only [T, mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hca | exact hca.symm
      obtain ⟨w, hwT, hwx, hwy⟩ : ∃ w ∈ T, w ≠ x ∧ w ≠ y := by
        simp only [T, mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact ⟨c, by simp [T], hne_ca, hne_bc.symm⟩
        · exact ⟨b, by simp [T], hne_ab.symm, hne_bc⟩
        · exact ⟨c, by simp [T], hne_bc.symm, hne_ca⟩
        · exact (hxy rfl).elim
        · exact ⟨a, by simp [T], hne_ab, hne_ca.symm⟩
        · exact ⟨b, by simp [T], hne_bc, hne_ab.symm⟩
        · exact ⟨a, by simp [T], hne_ca.symm, hne_ab⟩
        · exact (hxy rfl).elim
      have hTadj1 : G.Adj x w := by
        simp only [T, mem_insert, mem_singleton] at hx hwT
        rcases hx with rfl | rfl | rfl <;> rcases hwT with rfl | rfl | rfl <;>
          first | exact (hwx.symm rfl).elim | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hca | exact hca.symm
      have hTadj2 : G.Adj w y := by
        simp only [T, mem_insert, mem_singleton] at hwT hy
        rcases hwT with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact (hwy rfl).elim | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hca | exact hca.symm
      have hwz : w ≠ z := fun e => hz (e ▸ hwT)
      exact no_four_cycle_pts G hno4 hTadj1 hTadj2 hyz hxz.symm hxy hwz
    have hd_ab : da ≠ db := fun e => hno_cross a (by simp [T]) b (by simp [T]) da hdaT hne_ab hada (e ▸ hbdb)
    have hd_bc : db ≠ dc := fun e => hno_cross b (by simp [T]) c (by simp [T]) db hdbT hne_bc hbdb (e ▸ hcdc)
    have hd_ca : dc ≠ da := fun e => hno_cross c (by simp [T]) a (by simp [T]) dc hdcT hne_ca hcdc (e ▸ hada)
    have hno_d_ab : ¬ G.Adj da db := fun h =>
      no_four_cycle_pts G hno4 hab hbdb h.symm hada.symm (fun e => hdbT (e ▸ by simp [T])) (fun e => hdaT (e ▸ by simp [T]))
    have hno_d_bc : ¬ G.Adj db dc := fun h =>
      no_four_cycle_pts G hno4 hbc hcdc h.symm hbdb.symm (fun e => hdcT (e ▸ by simp [T])) (fun e => hdbT (e ▸ by simp [T]))
    have hno_d_ca : ¬ G.Adj dc da := fun h =>
      no_four_cycle_pts G hno4 hca hada h.symm hcdc.symm (fun e => hdaT (e ▸ by simp [T])) (fun e => hdcT (e ▸ by simp [T]))
    let D : Finset V := {da, db, dc}
    have hDcard : D.card = 3 := by
      dsimp [D]; rw [card_insert_of_notMem, card_pair hd_bc]; simp [hd_ab, hd_ca.symm]
    have hTD_disj : Disjoint T D := by
      rw [Finset.disjoint_right]
      intro z hz
      simp only [D, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hdaT
      · exact hdbT
      · exact hdcT
    let U : Finset V := T ∪ D
    have hUcard : U.card = 6 := by
      dsimp [U]; rw [card_union_of_disjoint hTD_disj, hTcard, hDcard]
    have hUle : 6 ≤ Fintype.card V := by
      rw [← hUcard]; exact card_le_univ U
    have hda_outside : ∀ w ∈ G.neighborFinset da, w ≠ a → w ∉ U := by
      intro w hw hwa hwU
      have hwadj : G.Adj da w := (G.mem_neighborFinset da w).mp hw
      simp only [U, mem_union, T, D, mem_insert, mem_singleton] at hwU
      rcases hwU with (h1 | h2 | h3) | (h4 | h5 | h6)
      · exact hwa h1
      · rw [h2] at hwadj; exact hno_cross a (by simp [T]) b (by simp [T]) da hdaT hne_ab hada hwadj.symm
      · rw [h3] at hwadj; exact hno_cross a (by simp [T]) c (by simp [T]) da hdaT hne_ca.symm hada hwadj.symm
      · rw [h4] at hwadj; exact G.loopless.irrefl da hwadj
      · rw [h5] at hwadj; exact hno_d_ab hwadj
      · rw [h6] at hwadj; exact hno_d_ca hwadj.symm
    have hdb_outside : ∀ w ∈ G.neighborFinset db, w ≠ b → w ∉ U := by
      intro w hw hwb hwU
      have hwadj : G.Adj db w := (G.mem_neighborFinset db w).mp hw
      simp only [U, mem_union, T, D, mem_insert, mem_singleton] at hwU
      rcases hwU with (h1 | h2 | h3) | (h4 | h5 | h6)
      · rw [h1] at hwadj; exact hno_cross b (by simp [T]) a (by simp [T]) db hdbT hne_ab.symm hbdb hwadj.symm
      · exact hwb h2
      · rw [h3] at hwadj; exact hno_cross b (by simp [T]) c (by simp [T]) db hdbT hne_bc hbdb hwadj.symm
      · rw [h4] at hwadj; exact hno_d_ab hwadj.symm
      · rw [h5] at hwadj; exact G.loopless.irrefl db hwadj
      · rw [h6] at hwadj; exact hno_d_bc hwadj
    have hda_rem : ((G.neighborFinset da).erase a).card = 2 := by
      rw [card_erase_of_mem ((G.mem_neighborFinset da a).mpr hada.symm),
        G.card_neighborFinset_eq_degree, hdeg da]
    have hdb_rem : ((G.neighborFinset db).erase b).card = 2 := by
      rw [card_erase_of_mem ((G.mem_neighborFinset db b).mpr hbdb.symm),
        G.card_neighborFinset_eq_degree, hdeg db]
    have hsub_da : (G.neighborFinset da).erase a ⊆ Uᶜ := fun w hw =>
      mem_compl.mpr (hda_outside w (mem_of_mem_erase hw) (mem_erase.mp hw).1)
    have hsub_db : (G.neighborFinset db).erase b ⊆ Uᶜ := fun w hw =>
      mem_compl.mpr (hdb_outside w (mem_of_mem_erase hw) (mem_erase.mp hw).1)
    have hinter_le : (((G.neighborFinset da).erase a) ∩ ((G.neighborFinset db).erase b)).card ≤ 1 := by
      calc (((G.neighborFinset da).erase a) ∩ ((G.neighborFinset db).erase b)).card
          ≤ (G.neighborFinset da ∩ G.neighborFinset db).card :=
            card_le_card (inter_subset_inter (erase_subset _ _) (erase_subset _ _))
        _ ≤ 1 := common_nbhd_le_one G hno4 hd_ab
    have hUc_ge : 3 ≤ Uᶜ.card := by
      have hun := card_union_add_card_inter ((G.neighborFinset da).erase a) ((G.neighborFinset db).erase b)
      have hle : (((G.neighborFinset da).erase a) ∪ ((G.neighborFinset db).erase b)).card ≤ Uᶜ.card :=
        card_le_card (union_subset hsub_da hsub_db)
      omega
    have h9 : 9 ≤ Fintype.card V := by
      have hc := card_compl U
      omega
    obtain ⟨m, hm⟩ := heven
    omega
  · push Not at htri
    have hcard_N : (G.neighborFinset v0).card = 3 := by
      rw [G.card_neighborFinset_eq_degree, hdeg v0]
    let C := insert v0 (G.neighborFinset v0)
    have hv0N : v0 ∉ G.neighborFinset v0 := fun h =>
      G.loopless.irrefl v0 ((G.mem_neighborFinset v0 v0).mp h)
    have hCcard : C.card = 4 := by
      dsimp [C]; rw [card_insert_of_notMem hv0N, hcard_N]
    let f : V → Finset V := fun u => (G.neighborFinset u).erase v0
    have hf_card : ∀ u ∈ G.neighborFinset v0, (f u).card = 2 := by
      intro u hu
      have huv0 : G.Adj u v0 := ((G.mem_neighborFinset v0 u).mp hu).symm
      dsimp [f]
      rw [card_erase_of_mem ((G.mem_neighborFinset u v0).mpr huv0),
        G.card_neighborFinset_eq_degree, hdeg u]
    have hf_sub : ∀ u ∈ G.neighborFinset v0, f u ⊆ Cᶜ := by
      intro u hu w hw
      have hwne : w ≠ v0 := (mem_erase.mp hw).1
      have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (mem_of_mem_erase hw)
      have hv0u : G.Adj v0 u := (G.mem_neighborFinset v0 u).mp hu
      rw [mem_compl]
      intro hwC
      simp only [C, mem_insert] at hwC
      rcases hwC with rfl | hwN
      · exact hwne rfl
      · exact htri v0 u w hv0u huw ((G.mem_neighborFinset v0 w).mp hwN).symm
    have hf_disj : Set.PairwiseDisjoint (↑(G.neighborFinset v0) : Set V) f := by
      intro x hx y hy hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro w hwx hwy
      have hwne : w ≠ v0 := (mem_erase.mp hwx).1
      have hxv0 : G.Adj x v0 := ((G.mem_neighborFinset v0 x).mp hx).symm
      have hyv0 : G.Adj y v0 := ((G.mem_neighborFinset v0 y).mp hy).symm
      have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp (mem_of_mem_erase hwx)
      have hyw : G.Adj y w := (G.mem_neighborFinset y w).mp (mem_of_mem_erase hwy)
      exact no_four_cycle_pts G hno4 hxv0 hyv0.symm hyw hxw.symm hxy hwne.symm
    have hbi_sub : (G.neighborFinset v0).biUnion f ⊆ Cᶜ :=
      biUnion_subset.mpr hf_sub
    have hbi_card : ((G.neighborFinset v0).biUnion f).card = 6 := by
      rw [card_biUnion hf_disj]
      calc ∑ u ∈ G.neighborFinset v0, (f u).card
          = ∑ _u ∈ G.neighborFinset v0, (2 : ℕ) := sum_congr rfl hf_card
        _ = 6 := by rw [sum_const, hcard_N]; rfl
    have hCc_ge : 6 ≤ Cᶜ.card := by
      rw [← hbi_card]; exact card_le_card hbi_sub
    have hCc_eq : Cᶜ.card = Fintype.card V - C.card := card_compl C
    have hCle : C.card ≤ Fintype.card V := card_le_univ C
    omega

/-- Triangle-free 2-connected cubic graphs (`girth ≥ 5`, `10 ≤ |V|`, `2 ∣ |V|`, `|N(u) ∩ N(v)| ≤ 1`,
no 4-cycle and no 8-cycle). -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ v, G.degree v = 3) →
    2 ∣ Fintype.card V →
    10 ≤ Fintype.card V →
    G.CliqueFree 3 →
    (∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- 2-connected cubic graphs containing a triangle (`10 ≤ |V|`, `2 ∣ |V|`, `|N(u) ∩ N(v)| ≤ 1`,
vertex-disjoint triangles, at most one edge between distinct triangles, no 4-cycle or 8-cycle). -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ v, G.degree v = 3) →
    2 ∣ Fintype.card V →
    10 ≤ Fintype.card V →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1) →
    (∀ u v w x y : V, G.Adj u v → G.Adj v w → G.Adj w u →
      G.Adj u x → G.Adj x y → G.Adj y u → ({v, w} : Finset V) = {x, y}) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H1_R1.H1 := by
  intro htf htri V G _ _ hmin hcut _ hdeg heven
  by_contra hno
  have hno48 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8 := by
    intro v c hc
    constructor
    · intro h4; exact hno ⟨2, v, c, by omega, hc, h4⟩
    · intro h8; exact hno ⟨3, v, c, by omega, hc, h8⟩
  have hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 := fun v c hc => (hno48 v c hc).1
  have hcomm : ∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 :=
    fun u v huv => common_nbhd_le_one G hno4 huv
  have h10 : 10 ≤ Fintype.card V := card_ge_ten_cubic G hmin hdeg heven hno4
  by_cases ht : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · have htd : ∀ u v w x y : V, G.Adj u v → G.Adj v w → G.Adj w u →
        G.Adj u x → G.Adj x y → G.Adj y u → ({v, w} : Finset V) = {x, y} :=
      fun u v w x y huv hvw hwu hux hxy hyu =>
        triangles_disjoint G hdeg hno4 huv hvw hwu hux hxy hyu
    exact hno (htri V G hmin hcut hdeg heven h10 ht hcomm htd hno48)
  · have hcf : G.CliqueFree 3 := by
      intro s hs
      obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
      exact ht ⟨a, b, c, hab, hbc, hac.symm⟩
    exact hno (htf V G hmin hcut hdeg heven h10 hcf hcomm hno48)

end OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H1_R1_H1_R1
