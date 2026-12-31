/-
Theorem A: the ring bound for hitting sets.
-/
import MinimizersMathlib.Basic

open Finset Classical

namespace MinimizersMathlib

variable {α : Type} [Fintype α] {w k : ℕ}

/-- Periodic extension of a word. -/
def ext {c : ℕ} (hc : 0 < c) (x : Fin c → α) : ℕ → α := fun n => x ⟨n % c, Nat.mod_lt _ hc⟩

theorem ext_period {c : ℕ} (hc : 0 < c) (x : Fin c → α) (i : ℕ) : ext hc x (i + c) = ext hc x i := by
  show x ⟨(i + c) % c, _⟩ = x ⟨i % c, _⟩
  congr 1
  apply Fin.ext
  simp

theorem win_ext {c : ℕ} (hc : 0 < c) (x : Fin c → α) : win c (ext hc x) 0 = x := by
  funext j
  show x ⟨(0 + j.val) % c, _⟩ = x j
  congr 1
  apply Fin.ext
  simp [Nat.mod_eq_of_lt j.isLt]

/-- Some rotation by fewer than `w` letters of any word lies in a hitting set. -/
theorem exists_rot_mem {C : Finset (Fin (w + k) → α)} (hC : IsHitting w k C) (hc : 0 < w + k)
    (y : Fin (w + k) → α) : ∃ j, j < w ∧ rotn j y ∈ C := by
  obtain ⟨j, hj, hm⟩ := hC (ext hc y)
  refine ⟨j, hj, ?_⟩
  have := win_rotn (ext_period hc y) 0 j
  rw [Nat.zero_add, win_ext] at this
  rwa [this] at hm

/-- A hitting set contains at least a `1/w` fraction of every necklace. -/
theorem cls_le_mul_hits {C : Finset (Fin (w + k) → α)} (hC : IsHitting w k C) (hc : 0 < w + k)
    (q : Necklace α (w + k)) : (cls q).card ≤ w * hits C q := by
  choose J hJw hJC using exists_rot_mem hC hc
  have : (cls q).card ≤ ((C.filter (fun x => neck x = q)) ×ˢ range w).card := by
    apply card_le_card_of_injOn (fun y => (rotn (J y) y, J y))
    · intro y hy
      simp only [cls, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy
      simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_ofPred_eq, coe_range, Set.mem_Iio]
      exact ⟨⟨hJC y, by rw [neck_rotn, hy]⟩, hJw y⟩
    · intro y _ y' _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [h2] at h1
      exact rotn_injective _ h1
  rw [card_product, card_range, Nat.mul_comm] at this
  exact this

theorem ceil_le_hits {C : Finset (Fin (w + k) → α)} (hC : IsHitting w k C) (hw : 0 < w)
    (q : Necklace α (w + k)) : ((cls q).card + w - 1) / w ≤ hits C q := by
  have h := cls_le_mul_hits hC (by omega) q
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hw, Nat.succ_mul, Nat.mul_comm]
  omega

/-- **Theorem A (ring bound).** Every hitting set has at least `ringBound` words. -/
theorem ringBound_le_card {C : Finset (Fin (w + k) → α)} (hC : IsHitting w k C) (hw : 0 < w) :
    ringBound α w (w + k) ≤ C.card := by
  rw [card_eq_sum_hits]
  exact Finset.sum_le_sum (fun q _ => ceil_le_hits hC hw q)

end MinimizersMathlib
