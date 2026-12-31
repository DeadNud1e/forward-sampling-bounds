/-
Ladder rings `z^(c-b) o^b` as words; bridge to the Mathlib-free development
(`Minimizers.retile_hit`); the group inequality.
-/
import MinimizersMathlib.RingBound

open Finset Classical
open Minimizers (HitSet hitCount ladderRing sumTo)

set_option linter.unusedSectionVars false

namespace MinimizersMathlib

variable {α : Type} [Fintype α] {w k : ℕ}

/-- A hitting set of words as a `Minimizers.HitSet`. -/
def toHitSet (C : Finset (Fin (w + k) → α)) (hC : IsHitting w k C) : HitSet α w k where
  C := fun s => win (w + k) s 0 ∈ C
  loc := by
    intro s t h
    have : win (w + k) s 0 = win (w + k) t 0 := by
      funext j
      show s (0 + j.val) = t (0 + j.val)
      rw [Nat.zero_add]
      exact h j.val j.isLt
    rw [this]
  hit := by
    intro s
    obtain ⟨j, hj, hm⟩ := hC s
    refine ⟨j, hj, ?_⟩
    have : win (w + k) (fun n => s (j + n)) 0 = win (w + k) s j := by
      funext t
      show s (j + (0 + t.val)) = s (j + t.val)
      rw [Nat.zero_add]
    show win (w + k) (fun n => s (j + n)) 0 ∈ C
    rwa [this]

theorem toHitSet_C_iff (C : Finset (Fin (w + k) → α)) (hC : IsHitting w k C) (X : ℕ → α) (n : ℕ) :
    (toHitSet C hC).C (fun t => X (n + t)) ↔ win (w + k) X n ∈ C := by
  have : win (w + k) (fun t => X (n + t)) 0 = win (w + k) X n := by
    funext t
    show X (n + (0 + t.val)) = X (n + t.val)
    rw [Nat.zero_add]
  show win (w + k) (fun t => X (n + t)) 0 ∈ C ↔ _
  rw [this]

theorem hitCount_eq_card (C : Finset (Fin (w + k) → α)) (hC : IsHitting w k C) (X : ℕ → α)
    (n : ℕ) :
    hitCount (toHitSet C hC).C X n = ((range n).filter (fun j => win (w + k) X j ∈ C)).card := by
  induction n with
  | zero => simp [hitCount]
  | succ n ih =>
    rw [range_add_one, filter_insert]
    by_cases hc : win (w + k) X n ∈ C
    · rw [Minimizers.hitCount_hit _ _ _ ((toHitSet_C_iff C hC X n).2 hc), ih, if_pos hc,
        card_insert_of_notMem (by simp)]
    · rw [Minimizers.hitCount_miss _ _ _ (mt (toHitSet_C_iff C hC X n).1 hc), ih, if_neg hc]

theorem sumTo_eq_sum (f : ℕ → ℕ) (n : ℕ) : sumTo f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

/-! ### The ring `z^(c-b) o^b` -/

/-- The periodic sequence `(z^(c-b) o^b)^∞`, `c = w + k`. -/
def ringSeq (w k b : ℕ) (z o : α) : ℕ → α := ladderRing w k 1 b z o

theorem ringSeq_period (b : ℕ) (z o : α) (i : ℕ) :
    ringSeq w k b z o (i + (w + k)) = ringSeq w k b z o i :=
  Minimizers.ladderRing_period w k 1 b z o i

theorem ringSeq_eq (b : ℕ) (z o : α) (i : ℕ) (hb : b ≤ w + k) (hc : 0 < w + k) :
    ringSeq w k b z o i = if w + k - b ≤ i % (w + k) then o else z := by
  unfold ringSeq ladderRing
  apply if_congr _ rfl rfl
  have hi : i % (w + k) < w + k := Nat.mod_lt _ hc
  constructor
  · rintro ⟨t, ht, he⟩
    omega
  · intro h
    exact ⟨w + k - 1 - i % (w + k), by omega, by omega⟩

/-- The word `z^(c-b) o^b`. -/
def ringWord (w k b : ℕ) (z o : α) : Fin (w + k) → α := win (w + k) (ringSeq w k b z o) 0

theorem ringWord_apply (b : ℕ) (z o : α) (hb : b ≤ w + k) (j : Fin (w + k)) :
    ringWord w k b z o j = if w + k - b ≤ j.val then o else z := by
  show ringSeq w k b z o (0 + j.val) = _
  rw [Nat.zero_add, ringSeq_eq b z o _ hb j.pos, Nat.mod_eq_of_lt j.isLt]

theorem ring_window_ne {b : ℕ} {z o : α} (hzo : z ≠ o) (hb1 : 1 ≤ b) (hb : b + 1 ≤ w + k)
    {j j' : ℕ} (hjj : j < j') (hj' : j' < w + k) :
    win (w + k) (ringSeq w k b z o) j ≠ win (w + k) (ringSeq w k b z o) j' := by
  intro h
  have F : ∀ t, t < w + k →
      (w + k - b ≤ (j + t) % (w + k) ↔ w + k - b ≤ (j' + t) % (w + k)) := by
    intro t ht
    have e := congrFun h ⟨t, ht⟩
    simp only [win] at e
    rw [ringSeq_eq b z o _ (by omega) (by omega), ringSeq_eq b z o _ (by omega) (by omega)] at e
    by_cases h1 : w + k - b ≤ (j + t) % (w + k) <;> by_cases h2 : w + k - b ≤ (j' + t) % (w + k)
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · rw [if_pos h1, if_neg h2] at e; exact absurd e.symm hzo
    · rw [if_neg h1, if_pos h2] at e; exact absurd e hzo
    · exact ⟨fun a => absurd a h1, fun a => absurd a h2⟩
  -- step 1: t = c - j'
  have s1 := F (w + k - j') (by omega)
  have e1 : (j + (w + k - j')) % (w + k) = j + (w + k - j') := Nat.mod_eq_of_lt (by omega)
  have e2 : (j' + (w + k - j')) % (w + k) = 0 := by
    rw [show j' + (w + k - j') = w + k by omega, Nat.mod_self]
  rw [e1, e2] at s1
  have hd : b < j' - j := by
    by_contra hcon
    have := s1.1 (by omega)
    omega
  -- step 2
  by_cases hj : j ≤ w + k - b
  · have s2 := F (w + k - b - j) (by omega)
    have e3 : (j + (w + k - b - j)) % (w + k) = w + k - b := by
      rw [show j + (w + k - b - j) = w + k - b by omega]
      exact Nat.mod_eq_of_lt (by omega)
    have e4 : (j' + (w + k - b - j)) % (w + k) = j' - j - b := by
      rw [show j' + (w + k - b - j) = (j' - j - b) + (w + k) by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [e3, e4] at s2
    have := s2.1 (Nat.le_refl _)
    omega
  · have s2 := F (w + k + (w + k) - b - j) (by omega)
    have e3 : (j + (w + k + (w + k) - b - j)) % (w + k) = w + k - b := by
      rw [show j + (w + k + (w + k) - b - j) = (w + k - b) + (w + k) by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    have e4 : (j' + (w + k + (w + k) - b - j)) % (w + k) = j' - j - b := by
      rw [show j' + (w + k + (w + k) - b - j) = (j' - j - b) + (w + k) + (w + k) by omega,
        Nat.add_mod_right, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [e3, e4] at s2
    have := s2.1 (Nat.le_refl _)
    omega

theorem ring_window_injOn {b : ℕ} {z o : α} (hzo : z ≠ o) (hb1 : 1 ≤ b) (hb : b + 1 ≤ w + k) :
    Set.InjOn (win (w + k) (ringSeq w k b z o)) (range (w + k) : Set ℕ) := by
  intro j hj j' hj' h
  simp only [coe_range, Set.mem_Iio] at hj hj'
  rcases Nat.lt_trichotomy j j' with hlt | heq | hgt
  · exact absurd h (ring_window_ne hzo hb1 hb hlt hj')
  · exact heq
  · exact absurd h.symm (ring_window_ne hzo hb1 hb hgt hj)

/-- Shifts of the ring in `C` are distinct words of its necklace. -/
theorem count_le_hits (C : Finset (Fin (w + k) → α)) (hC : IsHitting w k C) {b : ℕ} {z o : α}
    (hzo : z ≠ o) (hb1 : 1 ≤ b) (hb : b + 1 ≤ w + k) :
    (toHitSet C hC).count (ringSeq w k b z o) ≤ hits C (neck (ringWord w k b z o)) := by
  show hitCount (toHitSet C hC).C (ringSeq w k b z o) (w + k) ≤ _
  rw [hitCount_eq_card]
  apply card_le_card_of_injOn (win (w + k) (ringSeq w k b z o))
  · intro j hj
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj
    simp only [coe_filter, Set.mem_ofPred_eq]
    refine ⟨hj.2, ?_⟩
    have := win_rotn (ringSeq_period (w := w) (k := k) b z o) 0 j
    rw [Nat.zero_add] at this
    rw [this, neck_rotn]
    rfl
  · exact (ring_window_injOn hzo hb1 hb).mono (by
      intro j hj
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj
      simpa using hj.1)

/-- **Group inequality.** `s + 2` consecutive ladder rings together contain at least
`(s + 2) m + 1` words of a hitting set. -/
theorem group_hits (C : Finset (Fin (w + k) → α)) (hC : IsHitting w k C) {m s : ℕ}
    (hc : w + k + s = m * w) (hs : s + 2 ≤ w) {z o : α} (hzo : z ≠ o) (b0 : ℕ) (hb0 : 1 ≤ b0)
    (hB : b0 + s + 2 ≤ w + k) :
    (s + 2) * m + 1 ≤ ∑ u ∈ range (s + 2), hits C (neck (ringWord w k (b0 + u) z o)) := by
  have key := Minimizers.retile_hit (toHitSet C hC) 1 b0 (s + 1) z o hb0 (by omega)
  rw [sumTo_eq_sum] at key
  have hmw : (m + 1) * w = m * w + w := by ring
  have hw0 : 0 < w := by omega
  have d1 : (w + k - 1 + w - 1) / w = m := by
    apply Nat.div_eq_of_lt_le
    · omega
    · omega
  have d2 : (w + k + 1 * (s + 1) + w - 1) / w = m + 1 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · have : (m + 1 + 1) * w = m * w + w + w := by ring
      omega
  rw [d1, d2] at key
  have le : ∑ u ∈ range (s + 1 + 1), (toHitSet C hC).count (ladderRing w k 1 (b0 + u) z o) ≤
      ∑ u ∈ range (s + 2), hits C (neck (ringWord w k (b0 + u) z o)) := by
    apply Finset.sum_le_sum
    intro u hu
    have hu' : u < s + 2 := mem_range.1 hu
    exact count_le_hits C hC hzo (by omega) (by omega)
  have : (s + 2) * m + 1 = (s + 1) * m + (m + 1) := by ring
  omega

/-- Several consecutive groups. -/
theorem groups_hits (C : Finset (Fin (w + k) → α)) (hC : IsHitting w k C) {m s : ℕ}
    (hc : w + k + s = m * w) (hs : s + 2 ≤ w) {z o : α} (hzo : z ≠ o) :
    ∀ G, G * (s + 2) + 1 ≤ w + k →
      G * ((s + 2) * m + 1) ≤
        ∑ v ∈ range (G * (s + 2)), hits C (neck (ringWord w k (1 + v) z o)) := by
  intro G
  induction G with
  | zero => intro _; simp
  | succ G ih =>
    intro hG
    have e : (G + 1) * (s + 2) = G * (s + 2) + (s + 2) := by ring
    rw [e] at hG ⊢
    rw [sum_range_add]
    have h1 := ih (by omega)
    have h2 := group_hits C hC hc hs hzo (1 + G * (s + 2)) (by omega) (by omega)
    have e2 : ∑ u ∈ range (s + 2), hits C (neck (ringWord w k (1 + (G * (s + 2) + u)) z o)) =
        ∑ u ∈ range (s + 2), hits C (neck (ringWord w k (1 + G * (s + 2) + u) z o)) :=
      Finset.sum_congr rfl (fun u _ => by rw [Nat.add_assoc])
    rw [e2]
    have e3 : (G + 1) * ((s + 2) * m + 1) = G * ((s + 2) * m + 1) + ((s + 2) * m + 1) := by ring
    omega

end MinimizersMathlib
