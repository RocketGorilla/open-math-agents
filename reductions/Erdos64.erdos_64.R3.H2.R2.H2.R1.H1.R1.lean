import OMAReductions.R_Erdos64_erdos_64_R3_H2_R2_H2_R1
import Mathlib

/-!
# Structural Reduction of Odd-Order Almost-Cubic Counterexamples to Erdős Problem #64

Reduces `OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1.H1` (2-connected graphs of odd order with one
degree-2 vertex `r` and every other vertex of degree 3) by proving unconditional structural
obstructions for any counterexample with no cycle of length `2 ^ k` (`k ≥ 2`), and splitting
cleanly on whether the two neighbors of `r` are adjacent (`r` lies in a triangle vs not):

1. **No 4-cycle and no 8-cycle** (`∀ v (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8`).
2. **At most one common neighbor for every distinct pair** (`∀ u v, u ≠ v → (N(u) ∩ N(v)).card ≤ 1`).
3. **Sharp order lower bound `9 ≤ Fintype.card V`** in BOTH regimes:
   - If the two neighbors `a, b` of `r` are adjacent (`H1`), their external neighbors `c, d`
     outside `{r, a, b}` are distinct and non-adjacent (any edge creates a 4-cycle), and their
     remaining neighbors outside `{r, a, b, c, d}` have union size at least `2 + 2 - 1 = 3`,
     giving `|V| ≥ 5 + 3 = 8`, hence **`9 ≤ Fintype.card V`** since `Odd (Fintype.card V)`.
   - If `a, b` are non-adjacent (`H2`), `{r}`, `{a, b}`, `N(a) \ {r}` (size 2), and `N(b) \ {r}`
     (size 2) are pairwise disjoint, giving `|V| ≥ 7`. Moreover `|V| = 7` is impossible: the
     4-vertex set `W = (N(a) \ {r}) ∪ (N(b) \ {r})` would have minimum induced degree `≥ 2`,
     and every 4-vertex simple graph with minimum degree `≥ 2` contains a 4-cycle (checked by
     `decide +kernel` over all `2 ^ 6 = 64` graphs on `Fin 4`)! Since `Odd (Fintype.card V)`,
     this forces **`9 ≤ Fintype.card V`** unconditionally!
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H1_R1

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

private lemma fin4_min_deg2_has_c4_aux (e01 e02 e03 e12 e13 e23 : Bool) :
    let adj : Fin 4 → Fin 4 → Bool := fun i j =>
      match i.val, j.val with
      | 0, 1 | 1, 0 => e01 | 0, 2 | 2, 0 => e02 | 0, 3 | 3, 0 => e03
      | 1, 2 | 2, 1 => e12 | 1, 3 | 3, 1 => e13 | 2, 3 | 3, 2 => e23
      | _, _ => false
    (∀ i : Fin 4, 2 ≤ (univ.filter fun j : Fin 4 => adj i j = true).card) →
    ∃ a b c d : Fin 4, a ≠ c ∧ b ≠ d ∧
      adj a b = true ∧ adj b c = true ∧ adj c d = true ∧ adj d a = true := by
  revert e01 e02 e03 e12 e13 e23
  decide +kernel

private lemma fin4_min_deg2_no_c4 {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4)
    (W : Finset V) (hW : W.card = 4)
    (hdeg2 : ∀ x ∈ W, 2 ≤ (W.filter (G.Adj x)).card) : False := by
  let e : Fin 4 ≃ W := (Fintype.equivFinOfCardEq (by simpa using hW : Fintype.card W = 4)).symm
  let g (a b : Fin 4) : Bool := decide (G.Adj (e a).1 (e b).1)
  let adj : Fin 4 → Fin 4 → Bool := fun i j =>
    match i.val, j.val with
    | 0, 1 | 1, 0 => g 0 1 | 0, 2 | 2, 0 => g 0 2 | 0, 3 | 3, 0 => g 0 3
    | 1, 2 | 2, 1 => g 1 2 | 1, 3 | 3, 1 => g 1 3 | 2, 3 | 3, 2 => g 2 3
    | _, _ => false
  have hmatch (a b : Fin 4) : adj a b = g a b := by
    fin_cases a <;> fin_cases b <;> dsimp only [adj, g] <;>
      first
      | rfl
      | exact (decide_eq_false (G.loopless.irrefl _)).symm
      | exact decide_eq_decide.mpr (G.adj_comm _ _)
  have hdeg_fin : ∀ i : Fin 4, 2 ≤ (univ.filter fun j : Fin 4 => adj i j = true).card := by
    intro i
    have h2 := hdeg2 (e i).1 (e i).2
    have hcard_eq : (univ.filter fun j : Fin 4 => adj i j = true).card =
        (W.filter (G.Adj (e i).1)).card := by
      refine card_bij (fun j _ => (e j).1) ?_ ?_ ?_
      · intro j hj
        have h1 : adj i j = true := (mem_filter.mp hj).2
        rw [hmatch] at h1
        exact mem_filter.mpr ⟨(e j).2, of_decide_eq_true h1⟩
      · intro j1 _ j2 _ heq
        exact e.injective (Subtype.ext heq)
      · intro w hw
        have hwW : w ∈ W := (mem_filter.mp hw).1
        have hwadj : G.Adj (e i).1 w := (mem_filter.mp hw).2
        refine ⟨e.symm ⟨w, hwW⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
        rw [hmatch]
        have h1 : (e (e.symm ⟨w, hwW⟩)).1 = w := by simp
        dsimp [g]
        rw [h1]
        exact decide_eq_true hwadj
    omega
  obtain ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩ :=
    fin4_min_deg2_has_c4_aux (g 0 1) (g 0 2) (g 0 3) (g 1 2) (g 1 3) (g 2 3) hdeg_fin
  change adj a b = true at hab
  change adj b c = true at hbc
  change adj c d = true at hcd
  change adj d a = true at hda
  rw [hmatch] at hab hbc hcd hda
  have h1 : G.Adj (e a).1 (e b).1 := of_decide_eq_true hab
  have h2 : G.Adj (e b).1 (e c).1 := of_decide_eq_true hbc
  have h3 : G.Adj (e c).1 (e d).1 := of_decide_eq_true hcd
  have h4 : G.Adj (e d).1 (e a).1 := of_decide_eq_true hda
  have hne_ac : (e a).1 ≠ (e c).1 := fun eq => hac (e.injective (Subtype.ext eq))
  have hne_bd : (e b).1 ≠ (e d).1 := fun eq => hbd (e.injective (Subtype.ext eq))
  exact no_four_cycle_pts G hno4 h1 h2 h3 h4 hne_ac hne_bd

private lemma card_ge_nine_root_tri {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (r a b : V) (h2 : G.degree r = 2) (hrest : ∀ x, x ≠ r → G.degree x = 3)
    (hodd : Odd (Fintype.card V))
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4)
    (hra : G.Adj r a) (hrb : G.Adj r b) (hab : G.Adj a b) :
    9 ≤ Fintype.card V := by
  have har : a ≠ r := (G.ne_of_adj hra).symm
  have hbr : b ≠ r := (G.ne_of_adj hrb).symm
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hda : G.degree a = 3 := hrest a har
  have hdb : G.degree b = 3 := hrest b hbr
  let T : Finset V := {r, a, b}
  have hTcard : T.card = 3 := by
    dsimp [T]; rw [card_insert_of_notMem, card_pair hne_ab]; simp [har.symm, hbr.symm]
  have hex_a : ∃ c ∉ T, G.Adj a c := by
    have hsub : ¬ G.neighborFinset a ⊆ T := by
      intro hs
      have hlt : (G.neighborFinset a).card < T.card := by
        apply card_lt_card; rw [ssubset_iff_subset_ne]
        exact ⟨hs, fun e => G.loopless.irrefl a ((G.mem_neighborFinset a a).mp (e ▸ by simp [T]))⟩
      rw [G.card_neighborFinset_eq_degree, hda, hTcard] at hlt; omega
    obtain ⟨c, hcN, hcT⟩ := not_subset.mp hsub
    exact ⟨c, hcT, (G.mem_neighborFinset a c).mp hcN⟩
  have hex_b : ∃ d ∉ T, G.Adj b d := by
    have hsub : ¬ G.neighborFinset b ⊆ T := by
      intro hs
      have hlt : (G.neighborFinset b).card < T.card := by
        apply card_lt_card; rw [ssubset_iff_subset_ne]
        exact ⟨hs, fun e => G.loopless.irrefl b ((G.mem_neighborFinset b b).mp (e ▸ by simp [T]))⟩
      rw [G.card_neighborFinset_eq_degree, hdb, hTcard] at hlt; omega
    obtain ⟨d, hdN, hdT⟩ := not_subset.mp hsub
    exact ⟨d, hdT, (G.mem_neighborFinset b d).mp hdN⟩
  obtain ⟨c, hcT, hac⟩ := hex_a
  obtain ⟨d, hdT, hbd⟩ := hex_b
  have hcr : c ≠ r := fun e => hcT (e ▸ by simp [T])
  have hdr : d ≠ r := fun e => hdT (e ▸ by simp [T])
  have hca : c ≠ a := fun e => hcT (e ▸ by simp [T])
  have hcb : c ≠ b := fun e => hcT (e ▸ by simp [T])
  have hda' : d ≠ a := fun e => hdT (e ▸ by simp [T])
  have hdb' : d ≠ b := fun e => hdT (e ▸ by simp [T])
  have hcd : c ≠ d := by
    intro e; subst e
    exact no_four_cycle_pts G hno4 hra hac hbd.symm hrb.symm hcr.symm hne_ab
  have hno_cd : ¬ G.Adj c d := fun h =>
    no_four_cycle_pts G hno4 hab hbd h.symm hac.symm hda'.symm hcb.symm
  have hno_bc : ¬ G.Adj b c := fun h =>
    no_four_cycle_pts G hno4 hra hac h.symm hrb.symm hcr.symm hne_ab
  have hno_ad : ¬ G.Adj a d := fun h =>
    no_four_cycle_pts G hno4 hra h hbd.symm hrb.symm hdr.symm hne_ab
  have hno_rc : ¬ G.Adj r c := by
    intro hrc
    have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset r := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with h1 | h2 | h3
      · rw [h1]; exact (G.mem_neighborFinset r a).mpr hra
      · rw [h2]; exact (G.mem_neighborFinset r b).mpr hrb
      · rw [h3]; exact (G.mem_neighborFinset r c).mpr hrc
    have h3 : 3 ≤ (G.neighborFinset r).card := by
      have hc3 : ({a, b, c} : Finset V).card = 3 := by
        rw [card_insert_of_notMem, card_pair hcb.symm]; simp [hne_ab, hca.symm]
      rw [← hc3]; exact card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, h2] at h3; omega
  have hno_rd : ¬ G.Adj r d := by
    intro hrd
    have hsub : ({a, b, d} : Finset V) ⊆ G.neighborFinset r := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with h1 | h2 | h3
      · rw [h1]; exact (G.mem_neighborFinset r a).mpr hra
      · rw [h2]; exact (G.mem_neighborFinset r b).mpr hrb
      · rw [h3]; exact (G.mem_neighborFinset r d).mpr hrd
    have h3 : 3 ≤ (G.neighborFinset r).card := by
      have hc3 : ({a, b, d} : Finset V).card = 3 := by
        rw [card_insert_of_notMem, card_pair hdb'.symm]; simp [hne_ab, hda'.symm]
      rw [← hc3]; exact card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, h2] at h3; omega
  let U : Finset V := T ∪ {c, d}
  have hTD : Disjoint T {c, d} := by
    rw [Finset.disjoint_right]
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hcT
    · exact hdT
  have hUcard : U.card = 5 := by
    dsimp [U]; rw [card_union_of_disjoint hTD, hTcard, card_pair hcd]
  have hc_out : (G.neighborFinset c).erase a ⊆ Uᶜ := by
    intro w hw
    have hwa : w ≠ a := (mem_erase.mp hw).1
    have hcw : G.Adj c w := (G.mem_neighborFinset c w).mp (mem_of_mem_erase hw)
    rw [mem_compl]; intro hwU
    simp only [U, mem_union, T, mem_insert, mem_singleton] at hwU
    rcases hwU with (h1 | h2 | h3) | (h4 | h5)
    · rw [h1] at hcw; exact hno_rc hcw.symm
    · exact hwa h2
    · rw [h3] at hcw; exact hno_bc hcw.symm
    · rw [h4] at hcw; exact G.loopless.irrefl c hcw
    · rw [h5] at hcw; exact hno_cd hcw
  have hd_out : (G.neighborFinset d).erase b ⊆ Uᶜ := by
    intro w hw
    have hwb : w ≠ b := (mem_erase.mp hw).1
    have hdw : G.Adj d w := (G.mem_neighborFinset d w).mp (mem_of_mem_erase hw)
    rw [mem_compl]; intro hwU
    simp only [U, mem_union, T, mem_insert, mem_singleton] at hwU
    rcases hwU with (h1 | h2 | h3) | (h4 | h5)
    · rw [h1] at hdw; exact hno_rd hdw.symm
    · rw [h2] at hdw; exact hno_ad hdw.symm
    · exact hwb h3
    · rw [h4] at hdw; exact hno_cd hdw.symm
    · rw [h5] at hdw; exact G.loopless.irrefl d hdw
  have hc_rem : ((G.neighborFinset c).erase a).card = 2 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset c a).mpr hac.symm),
      G.card_neighborFinset_eq_degree, hrest c hcr]
  have hd_rem : ((G.neighborFinset d).erase b).card = 2 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset d b).mpr hbd.symm),
      G.card_neighborFinset_eq_degree, hrest d hdr]
  have hinter : (((G.neighborFinset c).erase a) ∩ ((G.neighborFinset d).erase b)).card ≤ 1 := by
    calc (((G.neighborFinset c).erase a) ∩ ((G.neighborFinset d).erase b)).card
        ≤ (G.neighborFinset c ∩ G.neighborFinset d).card :=
          card_le_card (inter_subset_inter (erase_subset _ _) (erase_subset _ _))
      _ ≤ 1 := common_nbhd_le_one G hno4 hcd
  have hUc_ge : 3 ≤ Uᶜ.card := by
    have hun := card_union_add_card_inter ((G.neighborFinset c).erase a) ((G.neighborFinset d).erase b)
    have hle := card_le_card (union_subset hc_out hd_out)
    omega
  have h8 : 8 ≤ Fintype.card V := by
    have hUle : U.card ≤ Fintype.card V := card_le_univ U
    have hceq := card_compl U
    omega
  obtain ⟨k, hk⟩ := hodd
  omega

private lemma card_ge_nine_root_notri {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (r a b : V) (h2 : G.degree r = 2) (hrest : ∀ x, x ≠ r → G.degree x = 3)
    (hodd : Odd (Fintype.card V))
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4)
    (hra : G.Adj r a) (hrb : G.Adj r b) (hne_ab : a ≠ b) (hno_ab : ¬ G.Adj a b) :
    9 ≤ Fintype.card V := by
  have har : a ≠ r := (G.ne_of_adj hra).symm
  have hbr : b ≠ r := (G.ne_of_adj hrb).symm
  let C : Finset V := {r, a, b}
  have hCcard : C.card = 3 := by
    dsimp [C]; rw [card_insert_of_notMem, card_pair hne_ab]; simp [har.symm, hbr.symm]
  let Sa := (G.neighborFinset a).erase r
  let Sb := (G.neighborFinset b).erase r
  have hSa_card : Sa.card = 2 := by
    dsimp [Sa]; rw [card_erase_of_mem ((G.mem_neighborFinset a r).mpr hra.symm),
      G.card_neighborFinset_eq_degree, hrest a har]
  have hSb_card : Sb.card = 2 := by
    dsimp [Sb]; rw [card_erase_of_mem ((G.mem_neighborFinset b r).mpr hrb.symm),
      G.card_neighborFinset_eq_degree, hrest b hbr]
  have hSa_Sb : Disjoint Sa Sb := by
    rw [Finset.disjoint_left]
    intro w hwa hwb
    have hwr : w ≠ r := (mem_erase.mp hwa).1
    have haw : G.Adj a w := (G.mem_neighborFinset a w).mp (mem_of_mem_erase hwa)
    have hbw : G.Adj b w := (G.mem_neighborFinset b w).mp (mem_of_mem_erase hwb)
    exact no_four_cycle_pts G hno4 hra haw hbw.symm hrb.symm hwr.symm hne_ab
  let W : Finset V := Sa ∪ Sb
  have hWcard : W.card = 4 := by
    dsimp [W]; rw [card_union_of_disjoint hSa_Sb, hSa_card, hSb_card]
  have hW_sub : W ⊆ Cᶜ := by
    intro w hw
    rw [mem_compl]; intro hwC
    simp only [C, mem_insert, mem_singleton] at hwC
    rcases mem_union.mp hw with hwa | hwb
    · rcases hwC with h1 | h2' | h3
      · exact (mem_erase.mp hwa).1 h1
      · rw [h2'] at hwa; exact G.loopless.irrefl a ((G.mem_neighborFinset a a).mp (mem_of_mem_erase hwa))
      · rw [h3] at hwa; exact hno_ab ((G.mem_neighborFinset a b).mp (mem_of_mem_erase hwa))
    · rcases hwC with h1 | h2' | h3
      · exact (mem_erase.mp hwb).1 h1
      · rw [h2'] at hwb; exact hno_ab ((G.mem_neighborFinset b a).mp (mem_of_mem_erase hwb)).symm
      · rw [h3] at hwb; exact G.loopless.irrefl b ((G.mem_neighborFinset b b).mp (mem_of_mem_erase hwb))
  have h7 : 7 ≤ Fintype.card V := by
    have hCle : C.card ≤ Fintype.card V := card_le_univ C
    have hWle : W.card ≤ Cᶜ.card := card_le_card hW_sub
    have hceq := card_compl C
    omega
  have hne7 : Fintype.card V ≠ 7 := by
    intro hcard7
    have hCW_eq : W = Cᶜ := by
      apply eq_of_subset_of_card_le hW_sub
      have hceq := card_compl C
      omega
    have hNr : G.neighborFinset r = {a, b} := by
      apply (eq_of_subset_of_card_le _ _).symm
      · intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with h1 | h2'
        · rw [h1]; exact (G.mem_neighborFinset r a).mpr hra
        · rw [h2']; exact (G.mem_neighborFinset r b).mpr hrb
      · rw [G.card_neighborFinset_eq_degree, h2, card_pair hne_ab]
    have hdeg2 : ∀ w ∈ W, 2 ≤ (W.filter (G.Adj w)).card := by
      intro w hw
      have hwC : w ∉ C := mem_compl.mp (hW_sub hw)
      have hwr : w ≠ r := fun e => hwC (e ▸ by simp [C])
      have hno_rw : ¬ G.Adj w r := fun h => by
        have : w ∈ ({a, b} : Finset V) := by rw [← hNr]; exact (G.mem_neighborFinset r w).mpr h.symm
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact hwC (by simp [C])
        · exact hwC (by simp [C])
      have hnot_both : ¬ (G.Adj w a ∧ G.Adj w b) := fun ⟨hwa, hwb⟩ =>
        no_four_cycle_pts G hno4 hra hwa.symm hwb hrb.symm hwr.symm hne_ab
      have hC_inter_le : (G.neighborFinset w ∩ C).card ≤ 1 := by
        by_contra hgt
        obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < (G.neighborFinset w ∩ C).card)
        have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (mem_inter.mp hx).1
        have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (mem_inter.mp hy).1
        have hxC := (mem_inter.mp hx).2
        have hyC := (mem_inter.mp hy).2
        simp only [C, mem_insert, mem_singleton] at hxC hyC
        rcases hxC with rfl | rfl | rfl <;> rcases hyC with rfl | rfl | rfl
        · exact hno_rw hwx
        · exact hno_rw hwx
        · exact hno_rw hwx
        · exact hno_rw hwy
        · exact hxy rfl
        · exact hnot_both ⟨hwx, hwy⟩
        · exact hno_rw hwy
        · exact hnot_both ⟨hwy, hwx⟩
        · exact hxy rfl
      have hfilt : W.filter (G.Adj w) = G.neighborFinset w \ C := by
        ext z
        simp only [mem_filter, mem_sdiff, G.mem_neighborFinset, hCW_eq, mem_compl]
        tauto
      rw [hfilt, card_sdiff, inter_comm, G.card_neighborFinset_eq_degree, hrest w hwr]
      omega
    exact fin4_min_deg2_no_c4 G hno4 W hWcard hdeg2
  obtain ⟨k, hk⟩ := hodd
  omega

/-- Root `r` lies in a triangle (`∃ a b, G.Adj r a ∧ G.Adj r b ∧ G.Adj a b`), with
`Odd |V|`, `9 ≤ |V|`, `|N(u) ∩ N(v)| ≤ 1`, `C_4`-free, `C_8`-free. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    G.degree r = 2 → (∀ x, x ≠ r → G.degree x = 3) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∃ a b : V, G.Adj r a ∧ G.Adj r b ∧ G.Adj a b) →
    Odd (Fintype.card V) → 9 ≤ Fintype.card V →
    (∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Root `r` lies in no triangle (`∀ a b, G.Adj r a → G.Adj r b → ¬ G.Adj a b`), with
`Odd |V|`, `9 ≤ |V|` (excluding `|V| = 7` via `C_4`-freeness), `|N(u) ∩ N(v)| ≤ 1`,
`C_4`-free, `C_8`-free. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    G.degree r = 2 → (∀ x, x ≠ r → G.degree x = 3) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b : V, G.Adj r a → G.Adj r b → ¬ G.Adj a b) →
    Odd (Fintype.card V) → 9 ≤ Fintype.card V →
    (∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1.H1 := by
  intro hrt hrnt V G _ _ r h2 _ hcut _ _ _ hrest hodd
  by_contra hno
  have hno48 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8 := by
    intro v c hc
    constructor
    · intro h4; exact hno ⟨2, v, c, by omega, hc, h4⟩
    · intro h8; exact hno ⟨3, v, c, by omega, hc, h8⟩
  have hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 := fun v c hc => (hno48 v c hc).1
  have hcomm : ∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 :=
    fun u v huv => common_nbhd_le_one G hno4 huv
  have hNr_card : (G.neighborFinset r).card = 2 := by
    rw [G.card_neighborFinset_eq_degree, h2]
  obtain ⟨a, b, hab_ne, hNr_eq⟩ := card_eq_two.mp hNr_card
  have hra : G.Adj r a := (G.mem_neighborFinset r a).mp (by rw [hNr_eq]; simp)
  have hrb : G.Adj r b := (G.mem_neighborFinset r b).mp (by rw [hNr_eq]; simp)
  by_cases hab : G.Adj a b
  · have h9 : 9 ≤ Fintype.card V := card_ge_nine_root_tri G r a b h2 hrest hodd hno4 hra hrb hab
    exact hno (hrt V G r h2 hrest hcut ⟨a, b, hra, hrb, hab⟩ hodd h9 hcomm hno48)
  · have hno_rt : ∀ x y : V, G.Adj r x → G.Adj r y → ¬ G.Adj x y := by
      intro x y hrx hry hxy
      have hx : x ∈ ({a, b} : Finset V) := by rw [← hNr_eq]; exact (G.mem_neighborFinset r x).mpr hrx
      have hy : y ∈ ({a, b} : Finset V) := by rw [← hNr_eq]; exact (G.mem_neighborFinset r y).mpr hry
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact G.loopless.irrefl _ hxy
      · exact hab hxy
      · exact hab hxy.symm
      · exact G.loopless.irrefl _ hxy
    have h9 : 9 ≤ Fintype.card V :=
      card_ge_nine_root_notri G r a b h2 hrest hodd hno4 hra hrb hab_ne hab
    exact hno (hrnt V G r h2 hrest hcut hno_rt hodd h9 hcomm hno48)

end OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H1_R1
