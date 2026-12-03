import OMAReductions.R_Erdos64_erdos_64_R3_H2_R2_H1_R1
import Mathlib

/-!
# Girth-5 vs Girth-6 Moore-Bound Reduction for Triangle-Free 2-Connected Cubic Graphs (Erdős #64)

Reduces `OMA.R_Erdos64_erdos_64_R3_H2_R2_H1_R1.H1` (triangle-free 2-connected cubic graphs
with `6 ≤ |V|`) by proving unconditional structural obstructions for any counterexample with
no cycle of length `2 ^ k` (`k ≥ 2`) and splitting cleanly by the presence of a 5-cycle:

1. **No 4-cycle and no 8-cycle** (`∀ v (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8`).
2. **At most one common neighbor for every distinct pair** (`∀ u v, u ≠ v → (N(u) ∩ N(v)).card ≤ 1`).
3. **Even order** (`2 ∣ Fintype.card V`) via handshaking.
4. **Moore bound for girth `≥ 5`** (`10 ≤ Fintype.card V`, sharpening `6 ≤ |V|`): the
   distance-2 neighborhoods of the three neighbors of any vertex are pairwise disjoint of size 2.
5. **Moore bound for girth `≥ 6`** (`14 ≤ Fintype.card V` in `H2`): around any edge `u ~ v`,
   the sets `{u, v}`, `N(u) \ {v}` (size 2), `N(v) \ {u}` (size 2), the external neighbors of
   `N(u) \ {v}` (size 4), and the external neighbors of `N(v) \ {u}` (size 4) are all pairwise
   disjoint — any overlap creates a triangle, 4-cycle, or 5-cycle — giving `|V| ≥ 2 + 2 + 2 + 4 + 4 = 14`.

The two disjoint regimes are:
- `H1`: girth exact 5 (`∃ a b c d e, ...` 5-cycle), `10 ≤ |V|`, `2 ∣ |V|`, `|N(u) ∩ N(v)| ≤ 1`,
  `C_4`-free, `C_8`-free.
- `H2`: girth `≥ 6` (no 3-, 4-, or 5-cycle), `14 ≤ |V|`, `2 ∣ |V|`, `|N(u) ∩ N(v)| ≤ 1`,
  `C_4`-free, `C_8`-free.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R2_H1_R1_H1_R1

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

private lemma two_dvd_card {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v = 3) : 2 ∣ Fintype.card V := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg, sum_const, card_univ, smul_eq_mul] at hsum
  have hdiv : 2 ∣ Fintype.card V * 3 := ⟨G.edgeFinset.card, hsum⟩
  exact (Nat.Coprime.dvd_mul_right (by decide : Nat.Coprime 2 3)).mp hdiv

private lemma moore_girth5 {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hne : Nonempty V) (hdeg : ∀ v : V, G.degree v = 3)
    (hnotri : ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4) :
    10 ≤ Fintype.card V := by
  obtain ⟨v0⟩ := hne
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
    · exact hnotri ⟨v0, u, w, hv0u, huw, ((G.mem_neighborFinset v0 w).mp hwN).symm⟩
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
  have hbi_sub : (G.neighborFinset v0).biUnion f ⊆ Cᶜ := biUnion_subset.mpr hf_sub
  have hbi_card : ((G.neighborFinset v0).biUnion f).card = 6 := by
    rw [card_biUnion hf_disj]
    calc ∑ u ∈ G.neighborFinset v0, (f u).card
        = ∑ _u ∈ G.neighborFinset v0, (2 : ℕ) := sum_congr rfl hf_card
      _ = 6 := by rw [sum_const, hcard_N]; rfl
  have hCc_ge : 6 ≤ Cᶜ.card := by rw [← hbi_card]; exact card_le_card hbi_sub
  have hCc_eq : Cᶜ.card = Fintype.card V - C.card := card_compl C
  have hCle : C.card ≤ Fintype.card V := card_le_univ C
  omega

private lemma moore_girth6 {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hne : Nonempty V) (hdeg : ∀ v : V, G.degree v = 3)
    (hnotri : ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4)
    (hno5 : ¬ ∃ a b c d e : V,
      a ≠ c ∧ a ≠ d ∧ b ≠ d ∧ b ≠ e ∧ c ≠ e ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) :
    14 ≤ Fintype.card V := by
  obtain ⟨u⟩ := hne
  have hu_pos : (G.neighborFinset u).Nonempty := by
    rw [← card_pos, G.card_neighborFinset_eq_degree, hdeg u]; omega
  obtain ⟨v, hv⟩ := hu_pos
  have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
  have hne_uv : u ≠ v := G.ne_of_adj huv
  let Nu := (G.neighborFinset u).erase v
  let Nv := (G.neighborFinset v).erase u
  have hNu_card : Nu.card = 2 := by
    dsimp [Nu]; rw [card_erase_of_mem hv, G.card_neighborFinset_eq_degree, hdeg u]
  have hNv_card : Nv.card = 2 := by
    dsimp [Nv]
    rw [card_erase_of_mem ((G.mem_neighborFinset v u).mpr huv.symm),
      G.card_neighborFinset_eq_degree, hdeg v]
  have hNu_Nv : Disjoint Nu Nv := by
    rw [Finset.disjoint_left]
    intro x hxu hxv
    exact hnotri ⟨u, v, x, huv, (G.mem_neighborFinset v x).mp (mem_of_mem_erase hxv),
      ((G.mem_neighborFinset u x).mp (mem_of_mem_erase hxu)).symm⟩
  let B : Finset V := ({u, v} : Finset V) ∪ (Nu ∪ Nv)
  have huv_disj : Disjoint ({u, v} : Finset V) (Nu ∪ Nv) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_insert, mem_singleton] at hx1
    rcases mem_union.mp hx2 with hxu | hxv
    · rcases hx1 with h1 | h2
      · rw [h1] at hxu; exact G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (mem_of_mem_erase hxu))
      · exact (mem_erase.mp hxu).1 h2
    · rcases hx1 with h1 | h2
      · exact (mem_erase.mp hxv).1 h1
      · rw [h2] at hxv; exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (mem_of_mem_erase hxv))
  have hBcard : B.card = 6 := by
    dsimp [B]
    rw [card_union_of_disjoint huv_disj, card_pair hne_uv, card_union_of_disjoint hNu_Nv,
      hNu_card, hNv_card]
  let fu : V → Finset V := fun a => (G.neighborFinset a).erase u
  let fv : V → Finset V := fun b => (G.neighborFinset b).erase v
  let Su := Nu.biUnion fu
  let Sv := Nv.biUnion fv
  have hfu_card : ∀ a ∈ Nu, (fu a).card = 2 := by
    intro a ha
    have hau : G.Adj a u := ((G.mem_neighborFinset u a).mp (mem_of_mem_erase ha)).symm
    dsimp [fu]; rw [card_erase_of_mem ((G.mem_neighborFinset a u).mpr hau),
      G.card_neighborFinset_eq_degree, hdeg a]
  have hfv_card : ∀ b ∈ Nv, (fv b).card = 2 := by
    intro b hb
    have hbv : G.Adj b v := ((G.mem_neighborFinset v b).mp (mem_of_mem_erase hb)).symm
    dsimp [fv]; rw [card_erase_of_mem ((G.mem_neighborFinset b v).mpr hbv),
      G.card_neighborFinset_eq_degree, hdeg b]
  have hfu_disj : Set.PairwiseDisjoint (↑Nu : Set V) fu := by
    intro a1 ha1 a2 ha2 hne12
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw1 hw2
    have hwu : w ≠ u := (mem_erase.mp hw1).1
    have ha1u : G.Adj a1 u := ((G.mem_neighborFinset u a1).mp (mem_of_mem_erase ha1)).symm
    have ha2u : G.Adj a2 u := ((G.mem_neighborFinset u a2).mp (mem_of_mem_erase ha2)).symm
    have ha1w : G.Adj a1 w := (G.mem_neighborFinset a1 w).mp (mem_of_mem_erase hw1)
    have ha2w : G.Adj a2 w := (G.mem_neighborFinset a2 w).mp (mem_of_mem_erase hw2)
    exact no_four_cycle_pts G hno4 ha1u ha2u.symm ha2w ha1w.symm hne12 hwu.symm
  have hfv_disj : Set.PairwiseDisjoint (↑Nv : Set V) fv := by
    intro b1 hb1 b2 hb2 hne12
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw1 hw2
    have hwv : w ≠ v := (mem_erase.mp hw1).1
    have hb1v : G.Adj b1 v := ((G.mem_neighborFinset v b1).mp (mem_of_mem_erase hb1)).symm
    have hb2v : G.Adj b2 v := ((G.mem_neighborFinset v b2).mp (mem_of_mem_erase hb2)).symm
    have hb1w : G.Adj b1 w := (G.mem_neighborFinset b1 w).mp (mem_of_mem_erase hw1)
    have hb2w : G.Adj b2 w := (G.mem_neighborFinset b2 w).mp (mem_of_mem_erase hw2)
    exact no_four_cycle_pts G hno4 hb1v hb2v.symm hb2w hb1w.symm hne12 hwv.symm
  have hSu_card : Su.card = 4 := by
    dsimp [Su]; rw [card_biUnion hfu_disj]
    calc ∑ a ∈ Nu, (fu a).card = ∑ _a ∈ Nu, (2 : ℕ) := sum_congr rfl hfu_card
      _ = 4 := by rw [sum_const, hNu_card]; rfl
  have hSv_card : Sv.card = 4 := by
    dsimp [Sv]; rw [card_biUnion hfv_disj]
    calc ∑ b ∈ Nv, (fv b).card = ∑ _b ∈ Nv, (2 : ℕ) := sum_congr rfl hfv_card
      _ = 4 := by rw [sum_const, hNv_card]; rfl
  have hSu_sub : Su ⊆ Bᶜ := by
    intro w hw
    obtain ⟨a, haNu, hwa⟩ := mem_biUnion.mp hw
    have hau : G.Adj u a := (G.mem_neighborFinset u a).mp (mem_of_mem_erase haNu)
    have hav : a ≠ v := (mem_erase.mp haNu).1
    have haw : G.Adj a w := (G.mem_neighborFinset a w).mp (mem_of_mem_erase hwa)
    have hwu : w ≠ u := (mem_erase.mp hwa).1
    rw [mem_compl]
    intro hwB
    simp only [B, mem_union, mem_insert, mem_singleton] at hwB
    rcases hwB with (h1 | h2) | (hwNu | hwNv)
    · exact hwu h1
    · rw [h2] at haw; exact hnotri ⟨u, a, v, hau, haw, huv.symm⟩
    · exact hnotri ⟨u, a, w, hau, haw, ((G.mem_neighborFinset u w).mp (mem_of_mem_erase hwNu)).symm⟩
    · have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (mem_of_mem_erase hwNv)
      have hwu' : w ≠ u := (mem_erase.mp hwNv).1
      exact no_four_cycle_pts G hno4 huv hvw haw.symm hau.symm hwu'.symm hav.symm
  have hSv_sub : Sv ⊆ Bᶜ := by
    intro w hw
    obtain ⟨b, hbNv, hwb⟩ := mem_biUnion.mp hw
    have hvb : G.Adj v b := (G.mem_neighborFinset v b).mp (mem_of_mem_erase hbNv)
    have hbu : b ≠ u := (mem_erase.mp hbNv).1
    have hbw : G.Adj b w := (G.mem_neighborFinset b w).mp (mem_of_mem_erase hwb)
    have hwv : w ≠ v := (mem_erase.mp hwb).1
    rw [mem_compl]
    intro hwB
    simp only [B, mem_union, mem_insert, mem_singleton] at hwB
    rcases hwB with (h1 | h2) | (hwNu | hwNv)
    · rw [h1] at hbw; exact hnotri ⟨v, b, u, hvb, hbw, huv⟩
    · exact hwv h2
    · have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (mem_of_mem_erase hwNu)
      have hwv' : w ≠ v := (mem_erase.mp hwNu).1
      exact no_four_cycle_pts G hno4 huv.symm huw hbw.symm hvb.symm hwv'.symm hbu.symm
    · exact hnotri ⟨v, b, w, hvb, hbw, ((G.mem_neighborFinset v w).mp (mem_of_mem_erase hwNv)).symm⟩
  have hSu_Sv : Disjoint Su Sv := by
    rw [Finset.disjoint_left]
    intro w hwu_s hwv_s
    obtain ⟨a, haNu, hwa⟩ := mem_biUnion.mp hwu_s
    obtain ⟨b, hbNv, hwb⟩ := mem_biUnion.mp hwv_s
    have hua : G.Adj u a := (G.mem_neighborFinset u a).mp (mem_of_mem_erase haNu)
    have hav : a ≠ v := (mem_erase.mp haNu).1
    have haw : G.Adj a w := (G.mem_neighborFinset a w).mp (mem_of_mem_erase hwa)
    have hwu : w ≠ u := (mem_erase.mp hwa).1
    have hvb : G.Adj v b := (G.mem_neighborFinset v b).mp (mem_of_mem_erase hbNv)
    have hbu : b ≠ u := (mem_erase.mp hbNv).1
    have hbw : G.Adj b w := (G.mem_neighborFinset b w).mp (mem_of_mem_erase hwb)
    have hwv : w ≠ v := (mem_erase.mp hwb).1
    have hab : a ≠ b := fun e => Finset.disjoint_left.mp hNu_Nv haNu (e ▸ hbNv)
    exact hno5 ⟨u, a, w, b, v, hwu.symm, hbu.symm, hab, hav, hwv, hua, haw, hbw.symm, hvb.symm, huv.symm⟩
  have hBc_ge : 8 ≤ Bᶜ.card := by
    have h8 : (Su ∪ Sv).card = 8 := by rw [card_union_of_disjoint hSu_Sv, hSu_card, hSv_card]
    rw [← h8]; exact card_le_card (union_subset hSu_sub hSv_sub)
  have hBc_eq : Bᶜ.card = Fintype.card V - B.card := card_compl B
  have hBle : B.card ≤ Fintype.card V := card_le_univ B
  omega

/-- Girth-5 2-connected cubic graphs (`10 ≤ |V|`, `2 ∣ |V|`, `|N(u) ∩ N(v)| ≤ 1`,
contains a 5-cycle, no 3-, 4-, or 8-cycle). -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ x, G.degree x = 3) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∃ a b c d e : V, a ≠ c ∧ a ≠ d ∧ b ≠ d ∧ b ≠ e ∧ c ≠ e ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    2 ∣ Fintype.card V → 10 ≤ Fintype.card V →
    (∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Girth `≥ 6` 2-connected cubic graphs (`14 ≤ |V|` by the Moore bound, `2 ∣ |V|`,
`|N(u) ∩ N(v)| ≤ 1`, no 3-, 4-, 5-, or 8-cycle). -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ x, G.degree x = 3) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (¬ ∃ a b c d e : V, a ≠ c ∧ a ≠ d ∧ b ≠ d ∧ b ≠ e ∧ c ≠ e ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    2 ∣ Fintype.card V → 14 ≤ Fintype.card V →
    (∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R2_H1_R1.H1 := by
  intro hg5 hg6 V G _ _ hne hdeg hcut hnotri _
  by_contra hno
  have hno48 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8 := by
    intro v c hc
    constructor
    · intro h4; exact hno ⟨2, v, c, by omega, hc, h4⟩
    · intro h8; exact hno ⟨3, v, c, by omega, hc, h8⟩
  have hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 := fun v c hc => (hno48 v c hc).1
  have hcomm : ∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 :=
    fun u v huv => common_nbhd_le_one G hno4 huv
  have heven : 2 ∣ Fintype.card V := two_dvd_card G hdeg
  by_cases h5 : ∃ a b c d e : V, a ≠ c ∧ a ≠ d ∧ b ≠ d ∧ b ≠ e ∧ c ≠ e ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a
  · have h10 : 10 ≤ Fintype.card V := moore_girth5 G hne hdeg hnotri hno4
    exact hno (hg5 V G hne hdeg hcut hnotri h5 heven h10 hcomm hno48)
  · have h14 : 14 ≤ Fintype.card V := moore_girth6 G hne hdeg hnotri hno4 h5
    exact hno (hg6 V G hne hdeg hcut hnotri h5 heven h14 hcomm hno48)

end OMA.R_Erdos64_erdos_64_R3_H2_R2_H1_R1_H1_R1
