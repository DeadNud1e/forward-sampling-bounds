/-
Theorem B (V1): the ring bound is not attained when `k ≢ 1 (mod w)`.
-/
import MinimizersMathlib.Ladder

open Finset Classical

set_option linter.unusedSectionVars false

namespace MinimizersMathlib

variable {α : Type} [Fintype α] {w k : ℕ}

/-! ### Letter counts: an invariant of necklaces -/

/-- Number of occurrences of the letter `a` in the word `x`. -/
noncomputable def cnt {c : ℕ} (a : α) (x : Fin c → α) : ℕ := (univ.filter (fun j => x j = a)).card

theorem cnt_rotn_le {c : ℕ} (a : α) (n : ℕ) (x : Fin c → α) : cnt a (rotn n x) ≤ cnt a x := by
  apply card_le_card_of_injOn (fun j : Fin c => (⟨(j.val + n) % c, Nat.mod_lt _ j.pos⟩ : Fin c))
  · intro j hj
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj ⊢
    exact hj
  · intro j _ j' _ h
    have h' : (j.val + n) % c = (j'.val + n) % c := congrArg Fin.val h
    have h'' : j.val ≡ j'.val [MOD c] := Nat.ModEq.add_right_cancel' n h'
    apply Fin.ext
    have e := h''
    unfold Nat.ModEq at e
    rwa [Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt j'.isLt] at e

theorem cnt_rotn {c : ℕ} (a : α) (n : ℕ) (x : Fin c → α) : cnt a (rotn n x) = cnt a x := by
  apply Nat.le_antisymm (cnt_rotn_le a n x)
  have := cnt_rotn_le a (n * (c - 1)) (rotn n x)
  rwa [rotn_back] at this

theorem cnt_neck {c : ℕ} (a : α) {x y : Fin c → α} (h : neck x = neck y) : cnt a x = cnt a y := by
  obtain ⟨n, rfl⟩ := neck_eq_iff.1 h
  exact (cnt_rotn a n x).symm

theorem cnt_ring_o {b : ℕ} {z o : α} (hzo : z ≠ o) (hb : b ≤ w + k) :
    cnt o (ringWord w k b z o) = b := by
  unfold cnt
  have e1 : (univ.filter (fun j : Fin (w + k) => ringWord w k b z o j = o)) =
      univ.filter (fun j : Fin (w + k) => w + k - b ≤ j.val) := by
    ext j
    simp only [mem_filter, mem_univ, true_and]
    rw [ringWord_apply b z o hb j]
    by_cases h : w + k - b ≤ j.val
    · simp [h]
    · simp [h, hzo]
  rw [e1, card_filter, Fin.sum_univ_eq_sum_range (fun i => if w + k - b ≤ i then 1 else 0) (w + k),
    ← card_filter]
  have e2 : (range (w + k)).filter (fun i => w + k - b ≤ i) = Ico (w + k - b) (w + k) := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [e2, Nat.card_Ico]
  omega

theorem cnt_ring_pos {b : ℕ} {z o : α} (hb : b ≤ w + k) {a : α}
    (h : 0 < cnt a (ringWord w k b z o)) : a = z ∨ a = o := by
  obtain ⟨j, hj⟩ := card_pos.1 h
  simp only [mem_filter, mem_univ, true_and] at hj
  rw [ringWord_apply b z o hb j] at hj
  by_cases h' : w + k - b ≤ j.val
  · rw [if_pos h'] at hj; exact Or.inr hj.symm
  · rw [if_neg h'] at hj; exact Or.inl hj.symm

theorem cnt_ring_z {b : ℕ} {z o : α} (hb : b + 1 ≤ w + k) : 0 < cnt z (ringWord w k b z o) := by
  apply card_pos.2
  refine ⟨⟨0, by omega⟩, ?_⟩
  simp only [mem_filter, mem_univ, true_and]
  rw [ringWord_apply b z o (by omega)]
  rw [if_neg]
  simp only [not_le]
  omega

/-- Different ladder rings are different necklaces. -/
theorem ring_neck_inj {b b' : ℕ} {z o z' o' : α} (hzo : z ≠ o) (hzo' : z' ≠ o')
    (hb1 : 1 ≤ b) (hb : b + 1 ≤ w + k) (hb' : b' + 1 ≤ w + k)
    (h : neck (ringWord w k b z o) = neck (ringWord w k b' z' o')) :
    (z = z' ∧ o = o' ∧ b = b') ∨ (z = o' ∧ o = z') := by
  have ho : 0 < cnt o (ringWord w k b' z' o') := by
    rw [← cnt_neck o h, cnt_ring_o hzo (by omega)]; omega
  have hz : 0 < cnt z (ringWord w k b' z' o') := by
    rw [← cnt_neck z h]; exact cnt_ring_z hb
  rcases cnt_ring_pos (by omega) ho with ho1 | ho1 <;>
    rcases cnt_ring_pos (by omega) hz with hz1 | hz1
  · exact absurd (hz1.trans ho1.symm) hzo
  · exact Or.inr ⟨hz1, ho1⟩
  · refine Or.inl ⟨hz1, ho1, ?_⟩
    have e := cnt_neck o h
    rw [cnt_ring_o hzo (by omega)] at e
    subst ho1
    rw [cnt_ring_o hzo' (by omega)] at e
    exact e
  · exact absurd (hz1.trans ho1.symm) hzo

/-! ### The main inequality -/

/-- **General form.** `P` is any set of ordered pairs of distinct letters containing no pair
together with its reverse; `c + s = m w`, `s + 2 ≤ w`. -/
theorem card_ge_of_pairs {C : Finset (Fin (w + k) → α)} (hC : IsHitting w k C) {m s : ℕ}
    (hc : w + k + s = m * w) (hs : s + 2 ≤ w) (P : Finset (α × α))
    (hP1 : ∀ p ∈ P, p.1 ≠ p.2) (hP2 : ∀ p ∈ P, (p.2, p.1) ∉ P) :
    ringBound α w (w + k) + P.card * ((w + k - 1) / (s + 2)) ≤ C.card := by
  have hw : 0 < w := by omega
  have hG : (w + k - 1) / (s + 2) * (s + 2) + 1 ≤ w + k := by
    have := Nat.div_mul_le_self (w + k - 1) (s + 2)
    omega
  generalize (w + k - 1) / (s + 2) = G at hG ⊢
  let I : Finset ((α × α) × ℕ) := P ×ˢ range (G * (s + 2))
  let F : (α × α) × ℕ → Necklace α (w + k) := fun i => neck (ringWord w k (1 + i.2) i.1.1 i.1.2)
  have hF : ∀ i ∈ I, ∀ i' ∈ I, F i = F i' → i = i' := by
    intro i hi i' hi' h
    simp only [I, mem_product, mem_range] at hi hi'
    rcases ring_neck_inj (hP1 _ hi.1) (hP1 _ hi'.1) (by omega) (by omega) (by omega) h with
      ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · apply Prod.ext
      · exact Prod.ext h1 h2
      · show i.2 = i'.2
        omega
    · exfalso
      apply hP2 _ hi'.1
      have : (i'.1.2, i'.1.1) = i.1 := Prod.ext h1.symm h2.symm
      rw [this]
      exact hi.1
  let T : Finset (Necklace α (w + k)) := I.image F
  have hThits : ∑ q ∈ T, hits C q = ∑ p ∈ P, ∑ v ∈ range (G * (s + 2)),
      hits C (neck (ringWord w k (1 + v) p.1 p.2)) := by
    rw [sum_image hF, sum_product]
  have hlow : P.card * (G * ((s + 2) * m + 1)) ≤ ∑ q ∈ T, hits C q := by
    rw [hThits]
    have := card_nsmul_le_sum P
      (fun p => ∑ v ∈ range (G * (s + 2)), hits C (neck (ringWord w k (1 + v) p.1 p.2)))
      (G * ((s + 2) * m + 1))
      (fun p hp => groups_hits C hC hc hs (hP1 p hp) G hG)
    simpa [smul_eq_mul] using this
  have hmw : (m + 1) * w = m * w + w := by ring
  have hup : ∑ q ∈ T, ((cls q).card + w - 1) / w ≤ P.card * (G * (s + 2)) * m := by
    have h1 : ∑ q ∈ T, ((cls q).card + w - 1) / w ≤ T.card • m := by
      apply sum_le_card_nsmul
      intro q hq
      obtain ⟨i, _, rfl⟩ := mem_image.1 hq
      have := cls_card_le (α := α) (c := w + k) (by omega) (ringWord w k (1 + i.2) i.1.1 i.1.2)
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hw]
      show (cls (neck (ringWord w k (1 + i.2) i.1.1 i.1.2))).card + w - 1 < (m + 1) * w
      omega
    have h2 : T.card ≤ P.card * (G * (s + 2)) := by
      calc T.card ≤ I.card := card_image_le
        _ = P.card * (G * (s + 2)) := by simp [I, card_product]
    calc ∑ q ∈ T, ((cls q).card + w - 1) / w ≤ T.card * m := by simpa [smul_eq_mul] using h1
      _ ≤ P.card * (G * (s + 2)) * m := Nat.mul_le_mul_right m h2
  have hrest : ∑ q ∈ univ \ T, ((cls q).card + w - 1) / w ≤ ∑ q ∈ univ \ T, hits C q :=
    Finset.sum_le_sum (fun q _ => ceil_le_hits hC hw q)
  have s1 := sum_sdiff (f := fun q => hits C q) (subset_univ T)
  have s2 := sum_sdiff (f := fun q : Necklace α (w + k) => ((cls q).card + w - 1) / w)
    (subset_univ T)
  rw [card_eq_sum_hits]
  unfold ringBound
  have e : P.card * (G * ((s + 2) * m + 1)) = P.card * (G * (s + 2)) * m + P.card * G := by ring
  omega

/-- The set of ordered pairs `(a, b)` with `a` before `b` in a fixed enumeration of the alphabet. -/
noncomputable def ltPairs (α : Type) [Fintype α] : Finset (α × α) :=
  univ.filter (fun p => Fintype.equivFin α p.1 < Fintype.equivFin α p.2)

theorem ltPairs_card (α : Type) [Fintype α] :
    (ltPairs α).card = Fintype.card α * (Fintype.card α - 1) / 2 := by
  let e := Fintype.equivFin α
  let Gt : Finset (α × α) := univ.filter (fun p => e p.2 < e p.1)
  have hswap : Gt.card = (ltPairs α).card := by
    apply card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simpa [Gt, ltPairs, e] using hp
    · intro p _ p' _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro p hp
      exact ⟨(p.2, p.1), by simpa [Gt, ltPairs, e] using hp, rfl⟩
  have hdisj : Disjoint (ltPairs α) Gt := by
    rw [disjoint_left]
    intro p hp hp'
    simp only [ltPairs, Gt, mem_filter, mem_univ, true_and] at hp hp'
    exact lt_asymm hp hp'
  have hunion : ltPairs α ∪ Gt = (univ : Finset α).offDiag := by
    ext p
    simp only [ltPairs, Gt, mem_union, mem_filter, mem_univ, true_and, mem_offDiag]
    rw [lt_or_lt_iff_ne]
    exact e.injective.ne_iff
  have hsum : (ltPairs α).card + Gt.card = Fintype.card α * Fintype.card α - Fintype.card α := by
    rw [← card_union_of_disjoint hdisj, hunion, offDiag_card, card_univ]
  have hmul : Fintype.card α * (Fintype.card α - 1) =
      Fintype.card α * Fintype.card α - Fintype.card α := by
    rw [Nat.mul_sub_one]
  rw [hmul]
  omega

/-- **Theorem B (V1).** Let `w ≥ 2` and `k ≢ 1 (mod w)`. Every hitting set of words of length
`c = w + k` over an alphabet of `σ` letters has at least
`ringBound + σ(σ-1)/2 · ⌊(c-1)/(s+2)⌋` words, where `s = ⌈c/w⌉ w - c`. -/
theorem hitting_card_ge (hw : 2 ≤ w) (hk : k % w ≠ 1) {C : Finset (Fin (w + k) → α)}
    (hC : IsHitting w k C) :
    ringBound α w (w + k) +
      Fintype.card α * (Fintype.card α - 1) / 2 *
        ((w + k - 1) / ((w + k + w - 1) / w * w - (w + k) + 2)) ≤ C.card := by
  have h1 := Nat.div_add_mod (w + k + w - 1) w
  have h2 := Nat.mod_lt (w + k + w - 1) (show 0 < w by omega)
  have hcomm : (w + k + w - 1) / w * w = w * ((w + k + w - 1) / w) := Nat.mul_comm _ _
  have hne : (w + k + w - 1) % w ≠ 0 := by
    intro h0
    rw [h0] at h1
    apply hk
    generalize (w + k + w - 1) / w = m at h1
    have hm : 2 ≤ m := by
      by_contra hcon
      have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl <;> omega
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
    have e : w * (t + 2) = w * t + w + w := by ring
    have hk' : k = 1 + w * t := by omega
    rw [hk', Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hres := card_ge_of_pairs (α := α) hC (m := (w + k + w - 1) / w)
    (s := (w + k + w - 1) / w * w - (w + k)) (by omega) (by omega) (ltPairs α)
    (by
      intro p hp h
      simp only [ltPairs, mem_filter, mem_univ, true_and] at hp
      rw [h] at hp
      exact lt_irrefl _ hp)
    (by
      intro p hp hp'
      simp only [ltPairs, mem_filter, mem_univ, true_and] at hp hp'
      exact lt_asymm hp hp')
  rwa [ltPairs_card] at hres

/-- **The ring bound is not attained** when `k ≢ 1 (mod w)` and the alphabet has at least two
letters. -/
theorem ringBound_lt_card (hw : 2 ≤ w) (hk1 : 1 ≤ k) (hk : k % w ≠ 1) (hσ : 2 ≤ Fintype.card α)
    {C : Finset (Fin (w + k) → α)} (hC : IsHitting w k C) : ringBound α w (w + k) < C.card := by
  have h := hitting_card_ge hw hk hC
  have h1 := Nat.div_add_mod (w + k + w - 1) w
  have h2 := Nat.mod_lt (w + k + w - 1) (show 0 < w by omega)
  have hcomm : (w + k + w - 1) / w * w = w * ((w + k + w - 1) / w) := Nat.mul_comm _ _
  have hpairs : 1 ≤ Fintype.card α * (Fintype.card α - 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have : 2 * 1 ≤ Fintype.card α * (Fintype.card α - 1) := Nat.mul_le_mul hσ (by omega)
    omega
  have hk2 : k ≠ 1 := by
    rintro rfl
    exact hk (Nat.mod_eq_of_lt (by omega))
  have hgrp : 1 ≤ (w + k - 1) / ((w + k + w - 1) / w * w - (w + k) + 2) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos hpairs hgrp)) h

end MinimizersMathlib
