import OMAReductions.R_Erdos64_erdos_64_R3_H2_R2_H1_R1
import Mathlib

/-!
# Triangle-Partitioned vs Triangle-Free-Vertex Reduction for 2-Connected Cubic Graphs (Erdős #64)

Reduces `OMA.R_Erdos64_erdos_64_R3_H2_R2_H1_R1.H2` (2-connected cubic graphs containing a
triangle, with `4 ≤ |V|`) by proving unconditional structural obstructions for any
counterexample with no cycle of length `2 ^ k` (`k ≥ 2`) and splitting cleanly on whether
every vertex belongs to a triangle:

1. **No 4-cycle and no 8-cycle** (`∀ v (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8`).
2. **At most one common neighbor for every distinct pair** (`∀ u v, u ≠ v → (N(u) ∩ N(v)).card ≤ 1`).
3. **Every vertex lies in at most one triangle** (`triangles_disjoint`): hence triangles are
   pairwise vertex-disjoint.
4. **Sharp order lower bound `10 ≤ Fintype.card V`** (sharpening `4 ≤ |V|`), plus `2 ∣ |V|`.
5. **Divisibility by 6 and `12 ≤ |V|` in the triangle-covered regime (`H1`)**: when every
   vertex lies in a triangle, the triangles partition `V` into disjoint 3-element blocks, so
   `3 ∣ Fintype.card V`; combined with `2 ∣ Fintype.card V` and `10 ≤ Fintype.card V`, this
   forces **`6 ∣ Fintype.card V`** and **`12 ≤ Fintype.card V`**!

The two disjoint regimes are:
- `H1`: every vertex lies in a triangle (`∀ v, ∃ a b, G.Adj v a ∧ G.Adj a b ∧ G.Adj b v`),
  forcing `6 ∣ |V|` and `12 ≤ |V|`, with pairwise vertex-disjoint triangles, `|N(u) ∩ N(v)| ≤ 1`,
  `C_4`-free, `C_8`-free.
- `H2`: some vertex lies in no triangle (`∃ v, ∀ a b, G.Adj v a → G.Adj v b → ¬ G.Adj a b`),
  with `∃` triangle, `2 ∣ |V|`, `10 ≤ |V|`, pairwise vertex-disjoint triangles,
  `|N(u) ∩ N(v)| ≤ 1`, `C_4`-free, `C_8`-free.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R2_H1_R1_H2_R1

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

private lemma triangles_disjoint {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v = 3)
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4)
    {u v w x y : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hux : G.Adj u x) (hxy : G.Adj x y) (hyu : G.Adj y u) :
    ({v, w} : Finset V) = {x, y} := by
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

private lemma card_ge_ten_with_tri {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v = 3)
    (heven : 2 ∣ Fintype.card V)
    (htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4) :
    10 ≤ Fintype.card V := by
  obtain ⟨a, b, c, hab, hbc, hca⟩ := htri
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
    exact no_four_cycle_pts G hno4 hTadj1 hTadj2 hyz hxz.symm hxy (fun e => hz (e ▸ hwT))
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
  have hUle : 6 ≤ Fintype.card V := by rw [← hUcard]; exact card_le_univ U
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

private lemma three_dvd_of_all_in_tri {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v = 3)
    (hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4)
    (hall : ∀ v : V, ∃ a b : V, G.Adj v a ∧ G.Adj a b ∧ G.Adj b v) :
    3 ∣ Fintype.card V := by
  let triOf (v : V) : Finset V :=
    {v, (hall v).choose, (hall v).choose_spec.choose}
  have htri_spec : ∀ v : V, v ∈ triOf v ∧ (triOf v).card = 3 ∧
      ∀ x ∈ triOf v, ∀ y ∈ triOf v, x ≠ y → G.Adj x y := by
    intro v
    set a := (hall v).choose
    set b := (hall v).choose_spec.choose
    have htri_def : triOf v = {v, a, b} := rfl
    rw [htri_def]
    have hspec : G.Adj v a ∧ G.Adj a b ∧ G.Adj b v := (hall v).choose_spec.choose_spec
    have hne_va : v ≠ a := G.ne_of_adj hspec.1
    have hne_ab : a ≠ b := G.ne_of_adj hspec.2.1
    have hne_bv : b ≠ v := G.ne_of_adj hspec.2.2
    refine ⟨by simp, ?_, ?_⟩
    · rw [card_insert_of_notMem, card_pair hne_ab]
      simp [hne_va, hne_bv.symm]
    · intro x hx y hy hxy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact (hxy rfl).elim | exact hspec.1 | exact hspec.1.symm | exact hspec.2.1 | exact hspec.2.1.symm | exact hspec.2.2 | exact hspec.2.2.symm
  have htri_eq : ∀ u v : V, u ∈ triOf v → triOf u = triOf v := by
    intro u v huv
    by_cases h : u = v
    · rw [h]
    · have hu_s := htri_spec u
      have hv_s := htri_spec v
      have hcard_er_u : ((triOf u).erase u).card = 2 := by
        rw [card_erase_of_mem hu_s.1, hu_s.2.1]
      have hcard_er_v : ((triOf v).erase u).card = 2 := by
        rw [card_erase_of_mem huv, hv_s.2.1]
      obtain ⟨a, b, hab, heq_u⟩ := card_eq_two.mp hcard_er_u
      obtain ⟨x, y, hxy, heq_v⟩ := card_eq_two.mp hcard_er_v
      have ha_in : a ∈ triOf u := mem_of_mem_erase (by rw [heq_u]; simp)
      have hb_in : b ∈ triOf u := mem_of_mem_erase (by rw [heq_u]; simp)
      have ha_ne : a ≠ u := (mem_erase.mp (by rw [heq_u]; simp)).1
      have hb_ne : b ≠ u := (mem_erase.mp (by rw [heq_u]; simp)).1
      have hx_in : x ∈ triOf v := mem_of_mem_erase (by rw [heq_v]; simp)
      have hy_in : y ∈ triOf v := mem_of_mem_erase (by rw [heq_v]; simp)
      have hx_ne : x ≠ u := (mem_erase.mp (by rw [heq_v]; simp)).1
      have hy_ne : y ≠ u := (mem_erase.mp (by rw [heq_v]; simp)).1
      have hpair : ({a, b} : Finset V) = {x, y} :=
        triangles_disjoint G hdeg hno4
          (hu_s.2.2 u hu_s.1 a ha_in ha_ne.symm)
          (hu_s.2.2 a ha_in b hb_in hab)
          (hu_s.2.2 b hb_in u hu_s.1 hb_ne)
          (hv_s.2.2 u huv x hx_in hx_ne.symm)
          (hv_s.2.2 x hx_in y hy_in hxy)
          (hv_s.2.2 y hy_in u huv hy_ne)
      rw [← insert_erase hu_s.1, ← insert_erase huv, heq_u, heq_v, hpair]
  let B : Finset (Finset V) := univ.image triOf
  have hcover : B.biUnion id = (univ : Finset V) := by
    ext v
    simp only [B, mem_biUnion, mem_image, mem_univ, true_and, id_eq, iff_true]
    exact ⟨triOf v, ⟨v, rfl⟩, (htri_spec v).1⟩
  have hdisj : Set.PairwiseDisjoint (↑B : Set (Finset V)) id := by
    intro s hs t ht hst
    obtain ⟨u, _, rfl⟩ := mem_image.mp hs
    obtain ⟨v, _, rfl⟩ := mem_image.mp ht
    rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
    intro w hwu hwv
    exact hst ((htri_eq w u hwu).symm.trans (htri_eq w v hwv))
  have hcard : Fintype.card V = 3 * B.card := by
    calc Fintype.card V = (univ : Finset V).card := rfl
      _ = (B.biUnion id).card := by rw [hcover]
      _ = ∑ s ∈ B, s.card := card_biUnion hdisj
      _ = ∑ _s ∈ B, (3 : ℕ) := by
          apply sum_congr rfl
          intro s hs
          obtain ⟨v, _, rfl⟩ := mem_image.mp hs
          exact (htri_spec v).2.1
      _ = 3 * B.card := by rw [sum_const, smul_eq_mul]; ring
  exact ⟨B.card, hcard⟩

/-- Triangle-covered 2-connected cubic graphs (`∀ v`, `v` lies in a triangle): triangles
partition `V`, forcing `6 ∣ |V|` and `12 ≤ |V|`, with `|N(u) ∩ N(v)| ≤ 1`, `C_4`-free, `C_8`-free. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ x, G.degree x = 3) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ v : V, ∃ a b : V, G.Adj v a ∧ G.Adj a b ∧ G.Adj b v) →
    6 ∣ Fintype.card V → 12 ≤ Fintype.card V →
    (∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1) →
    (∀ u v w x y : V, G.Adj u v → G.Adj v w → G.Adj w u →
      G.Adj u x → G.Adj x y → G.Adj y u → ({v, w} : Finset V) = {x, y}) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Mixed 2-connected cubic graphs (contains both a triangle and a vertex in no triangle):
`2 ∣ |V|`, `10 ≤ |V|`, vertex-disjoint triangles, `|N(u) ∩ N(v)| ≤ 1`, `C_4`-free, `C_8`-free. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ x, G.degree x = 3) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∃ v : V, ∀ a b : V, G.Adj v a → G.Adj v b → ¬ G.Adj a b) →
    2 ∣ Fintype.card V → 10 ≤ Fintype.card V →
    (∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1) →
    (∀ u v w x y : V, G.Adj u v → G.Adj v w → G.Adj w u →
      G.Adj u x → G.Adj x y → G.Adj y u → ({v, w} : Finset V) = {x, y}) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R2_H1_R1.H2 := by
  intro hall_tri hmixed V G _ _ hne hdeg hcut htri _
  by_contra hno
  have hno48 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8 := by
    intro v c hc
    constructor
    · intro h4; exact hno ⟨2, v, c, by omega, hc, h4⟩
    · intro h8; exact hno ⟨3, v, c, by omega, hc, h8⟩
  have hno4 : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 := fun v c hc => (hno48 v c hc).1
  have hcomm : ∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 :=
    fun u v huv => common_nbhd_le_one G hno4 huv
  have htd : ∀ u v w x y : V, G.Adj u v → G.Adj v w → G.Adj w u →
      G.Adj u x → G.Adj x y → G.Adj y u → ({v, w} : Finset V) = {x, y} :=
    fun u v w x y huv hvw hwu hux hxy hyu =>
      triangles_disjoint G hdeg hno4 huv hvw hwu hux hxy hyu
  have heven : 2 ∣ Fintype.card V := two_dvd_card G hdeg
  have h10 : 10 ≤ Fintype.card V := card_ge_ten_with_tri G hdeg heven htri hno4
  by_cases hall : ∀ v : V, ∃ a b : V, G.Adj v a ∧ G.Adj a b ∧ G.Adj b v
  · have h3 : 3 ∣ Fintype.card V := three_dvd_of_all_in_tri G hdeg hno4 hall
    have h6 : 6 ∣ Fintype.card V := (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) heven h3)
    have h12 : 12 ≤ Fintype.card V := by
      obtain ⟨k, hk⟩ := h6
      omega
    exact hno (hall_tri V G hne hdeg hcut hall h6 h12 hcomm htd hno48)
  · push Not at hall
    have hex_nt : ∃ v : V, ∀ a b : V, G.Adj v a → G.Adj v b → ¬ G.Adj a b := by
      obtain ⟨v, hv⟩ := hall
      exact ⟨v, fun a b hva hvb hab => hv a b hva hab hvb.symm⟩
    exact hno (hmixed V G hne hdeg hcut htri hex_nt heven h10 hcomm htd hno48)

end OMA.R_Erdos64_erdos_64_R3_H2_R2_H1_R1_H2_R1
