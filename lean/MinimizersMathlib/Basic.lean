/-
Words, cyclic rotation, necklaces (rotation classes), hitting sets, and the ring bound.
-/
import Mathlib
import Minimizers

open Finset Classical

namespace MinimizersMathlib

variable {α : Type} {c : ℕ}

/-- Cyclic rotation of a word of length `c` by `n` letters. -/
def rotn (n : ℕ) (x : Fin c → α) : Fin c → α :=
  fun j => x ⟨(j.val + n) % c, Nat.mod_lt _ j.pos⟩

theorem rotn_zero (x : Fin c → α) : rotn 0 x = x := by
  funext j
  show x ⟨(j.val + 0) % c, _⟩ = x j
  congr 1
  apply Fin.ext
  simp [Nat.mod_eq_of_lt j.isLt]

theorem rotn_add (m n : ℕ) (x : Fin c → α) : rotn m (rotn n x) = rotn (m + n) x := by
  funext j
  show x ⟨((j.val + m) % c + n) % c, _⟩ = x ⟨(j.val + (m + n)) % c, _⟩
  congr 1
  apply Fin.ext
  simp [Nat.mod_add_mod, Nat.add_assoc]

theorem rotn_mul_len (n : ℕ) (x : Fin c → α) : rotn (n * c) x = x := by
  funext j
  show x ⟨(j.val + n * c) % c, _⟩ = x j
  congr 1
  apply Fin.ext
  simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

theorem rotn_mod (n : ℕ) (x : Fin c → α) : rotn (n % c) x = rotn n x := by
  funext j
  show x ⟨(j.val + n % c) % c, _⟩ = x ⟨(j.val + n) % c, _⟩
  congr 1
  apply Fin.ext
  simp [Nat.add_mod_mod]

theorem rotn_back (n : ℕ) (x : Fin c → α) : rotn (n * (c - 1)) (rotn n x) = x := by
  rcases Nat.eq_zero_or_pos c with h | h
  · subst h
    funext j
    exact j.elim0
  · rw [rotn_add]
    have : n * (c - 1) + n = n * c := by
      obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
      simp [Nat.mul_succ]
    rw [this, rotn_mul_len]

theorem rotn_injective (n : ℕ) : Function.Injective (rotn (α := α) (c := c) n) := by
  intro x y h
  have := congrArg (rotn (n * (c - 1))) h
  rwa [rotn_back, rotn_back] at this

/-- Two words are equivalent if one is a cyclic rotation of the other. -/
def rotSetoid (α : Type) (c : ℕ) : Setoid (Fin c → α) where
  r x y := ∃ n, rotn n x = y
  iseqv :=
    ⟨fun x => ⟨0, rotn_zero x⟩,
     by
      rintro x y ⟨n, rfl⟩
      exact ⟨n * (c - 1), rotn_back n x⟩,
     by
      rintro x y z ⟨n, rfl⟩ ⟨m, rfl⟩
      exact ⟨m + n, (rotn_add m n x).symm⟩⟩

/-- A necklace: a class of words up to cyclic rotation. -/
abbrev Necklace (α : Type) (c : ℕ) := Quotient (rotSetoid α c)

/-- The necklace of a word. -/
def neck (x : Fin c → α) : Necklace α c := Quotient.mk (rotSetoid α c) x

theorem neck_rotn (n : ℕ) (x : Fin c → α) : neck (rotn n x) = neck x :=
  (Quotient.sound (s := rotSetoid α c) ⟨n, rfl⟩ : neck x = neck (rotn n x)).symm

theorem neck_eq_iff {x y : Fin c → α} : neck x = neck y ↔ ∃ n, rotn n x = y :=
  ⟨fun h => Quotient.exact (s := rotSetoid α c) h, fun h => Quotient.sound (s := rotSetoid α c) h⟩

/-- The window of length `c` of the sequence `X` at position `i`. -/
def win (c : ℕ) (X : ℕ → α) (i : ℕ) : Fin c → α := fun t => X (i + t.val)

theorem per_mul {X : ℕ → α} (hX : ∀ i, X (i + c) = X i) (r q : ℕ) : X (r + c * q) = X r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, hX, ih]

theorem per_mod {X : ℕ → α} (hX : ∀ i, X (i + c) = X i) (i m : ℕ) : X (i + m % c) = X (i + m) := by
  conv_rhs => rw [← Nat.mod_add_div m c, ← Nat.add_assoc]
  rw [per_mul hX]

theorem win_rotn {X : ℕ → α} (hX : ∀ i, X (i + c) = X i) (i n : ℕ) :
    win c X (i + n) = rotn n (win c X i) := by
  funext j
  show X (i + n + j.val) = X (i + (j.val + n) % c)
  rw [per_mod hX]
  congr 1
  omega

/-- A set `C` of words of length `w + k` is a *hitting set* if among any `w` consecutive
windows of any sequence at least one lies in `C`. -/
def IsHitting (w k : ℕ) (C : Finset (Fin (w + k) → α)) : Prop :=
  ∀ X : ℕ → α, ∃ j, j < w ∧ win (w + k) X j ∈ C

variable [Fintype α]

/-- The words of a necklace. -/
noncomputable def cls (q : Necklace α c) : Finset (Fin c → α) :=
  univ.filter (fun x => neck x = q)

/-- The ring (necklace) bound: the sum of `⌈size / w⌉` over all necklaces of length `c`. -/
noncomputable def ringBound (α : Type) [Fintype α] (w c : ℕ) : ℕ :=
  ∑ q : Necklace α c, ((cls q).card + w - 1) / w

/-- Number of words of `C` in the necklace `q`. -/
noncomputable def hits (C : Finset (Fin c → α)) (q : Necklace α c) : ℕ :=
  (C.filter (fun x => neck x = q)).card

theorem card_eq_sum_hits (C : Finset (Fin c → α)) : C.card = ∑ q : Necklace α c, hits C q :=
  Finset.card_eq_sum_card_fiberwise (f := neck) (t := univ) (fun _ _ => mem_univ _)

theorem cls_card_le (hc : 0 < c) (x : Fin c → α) : (cls (neck x)).card ≤ c := by
  have : cls (neck x) ⊆ (range c).image (fun n => rotn n x) := by
    intro y hy
    simp only [cls, mem_filter, mem_univ, true_and] at hy
    obtain ⟨n, rfl⟩ := neck_eq_iff.1 hy.symm
    exact mem_image.2 ⟨n % c, mem_range.2 (Nat.mod_lt _ hc), rotn_mod n x⟩
  calc (cls (neck x)).card ≤ ((range c).image (fun n => rotn n x)).card := card_le_card this
    _ ≤ (range c).card := card_image_le
    _ = c := card_range c

end MinimizersMathlib
