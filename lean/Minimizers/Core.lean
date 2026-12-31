/-
Abstract part: a "walk" P : Nat → Nat of an optimal ring (Lemmas A and B).
No Mathlib.
-/
namespace Minimizers

/-- Number of jumps `P (j+1) ≠ P j` among `j < n`. -/
def jumpCount (P : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => jumpCount P n + (if P (n + 1) ≠ P n then 1 else 0)

theorem jumpCount_mono (P : Nat → Nat) (n d : Nat) :
    jumpCount P n ≤ jumpCount P (n + d) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have : jumpCount P (n + (d + 1)) = jumpCount P (n + d) +
        (if P (n + d + 1) ≠ P (n + d) then 1 else 0) := rfl
    omega

theorem jumpCount_le (P : Nat → Nat) {m n : Nat} (h : m ≤ n) :
    jumpCount P m ≤ jumpCount P n := by
  have := jumpCount_mono P m (n - m)
  have e : m + (n - m) = n := by omega
  rwa [e] at this

theorem jumpCount_jump (P : Nat → Nat) {x : Nat} (h : P (x + 1) ≠ P x) :
    jumpCount P (x + 1) = jumpCount P x + 1 := by
  simp [jumpCount, h]

theorem jumpCount_three (P : Nat → Nat) {x y z n : Nat}
    (hxy : x < y) (hyz : y < z) (hzn : z < n)
    (jx : P (x + 1) ≠ P x) (jy : P (y + 1) ≠ P y) (jz : P (z + 1) ≠ P z) :
    jumpCount P x + 3 ≤ jumpCount P n := by
  have h1 := jumpCount_jump P jx
  have h2 := jumpCount_jump P jy
  have h3 := jumpCount_jump P jz
  have l1 := jumpCount_le P (show x + 1 ≤ y by omega)
  have l2 := jumpCount_le P (show y + 1 ≤ z by omega)
  have l3 := jumpCount_le P (show z + 1 ≤ n by omega)
  omega

theorem jumpCount_period (P : Nat → Nat) (c : Nat)
    (per : ∀ j, P (j + c) = P j + c) (a : Nat) :
    jumpCount P (a + c) = jumpCount P a + jumpCount P c := by
  induction a with
  | zero => simp [jumpCount]
  | succ a ih =>
    have e : a + 1 + c = (a + c) + 1 := by omega
    rw [e]
    have s1 : jumpCount P (a + c + 1) = jumpCount P (a + c) +
        (if P (a + c + 1) ≠ P (a + c) then 1 else 0) := rfl
    have s2 : jumpCount P (a + 1) = jumpCount P a +
        (if P (a + 1) ≠ P a then 1 else 0) := rfl
    have p1 := per a
    have p2 := per (a + 1)
    have e2 : a + 1 + c = a + c + 1 := by omega
    rw [e2] at p2
    by_cases hj : P (a + 1) ≠ P a
    · have hj' : P (a + c + 1) ≠ P (a + c) := by omega
      rw [ite_eq_left hj'] at s1
      rw [ite_eq_left hj] at s2
      omega
    · have hj' : ¬ P (a + c + 1) ≠ P (a + c) := by omega
      rw [ite_eq_right hj'] at s1
      rw [ite_eq_right hj] at s2
      omega

/-- The walk of a ring with at most two charges, for parameters `w`, `k`, period `c = w + k`. -/
structure Walk (w k : Nat) (P : Nat → Nat) : Prop where
  mono : ∀ j, P j ≤ P (j + 1)
  lo : ∀ j, j ≤ P j
  hi : ∀ j, P j < j + w
  per : ∀ j, P (j + (w + k)) = P j + (w + k)
  no3 : ∀ a b d, a < b → b < d → d < a + (w + k) →
    P (a + 1) ≠ P a → P (b + 1) ≠ P b → P (d + 1) ≠ P d → False

/-- A monotone, periodic, bounded `P` with at most two jumps per period is a `Walk`. -/
theorem Walk.of_jumpCount {w k : Nat} {P : Nat → Nat}
    (mono : ∀ j, P j ≤ P (j + 1)) (lo : ∀ j, j ≤ P j) (hi : ∀ j, P j < j + w)
    (per : ∀ j, P (j + (w + k)) = P j + (w + k))
    (cnt : jumpCount P (w + k) ≤ 2) : Walk w k P where
  mono := mono
  lo := lo
  hi := hi
  per := per
  no3 := by
    intro a b d hab hbd hda ja jb jd
    have h3 := jumpCount_three P hab hbd hda ja jb jd
    have hp := jumpCount_period P (w + k) per a
    omega

namespace Walk
variable {w k : Nat} {P : Nat → Nat}

theorem mono_add (h : Walk w k P) (i d : Nat) : P i ≤ P (i + d) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans ih (h.mono (i + d))

theorem mono_le (h : Walk w k P) {i j : Nat} (hij : i ≤ j) : P i ≤ P j := by
  have := h.mono_add i (j - i)
  have e : i + (j - i) = j := by omega
  rwa [e] at this

theorem first_jump_add (h : Walk w k P) (i d : Nat) (hlt : P i < P (i + d)) :
    ∃ a, i ≤ a ∧ a < i + d ∧ P a = P i ∧ P (a + 1) ≠ P a := by
  induction d with
  | zero => exact absurd hlt (Nat.lt_irrefl _)
  | succ d ih =>
    by_cases hd : P i < P (i + d)
    · obtain ⟨a, h1, h2, h3, h4⟩ := ih hd
      exact ⟨a, h1, by omega, h3, h4⟩
    · have := h.mono_add i d
      have e : P (i + d) = P i := by omega
      refine ⟨i + d, by omega, by omega, e, ?_⟩
      have : P (i + d + 1) = P (i + (d + 1)) := rfl
      omega

theorem first_jump (h : Walk w k P) {i j : Nat} (hij : i ≤ j) (hlt : P i < P j) :
    ∃ a, i ≤ a ∧ a < j ∧ P a = P i ∧ P (a + 1) ≠ P a := by
  have e : i + (j - i) = j := by omega
  have := h.first_jump_add i (j - i) (by rw [e]; exact hlt)
  rwa [e] at this

/-- Between two positions less than a period apart whose values differ by less than `c`,
the walk takes only the two end values. -/
theorem between (h : Walk w k P) {i m j : Nat} (him : i ≤ m) (hmj : m ≤ j)
    (hj : j < i + (w + k)) (hlt : P j < P i + (w + k)) :
    P m = P i ∨ P m = P j := by
  have h1 := h.mono_le him
  have h2 := h.mono_le hmj
  by_cases e1 : P m = P i
  · exact Or.inl e1
  by_cases e2 : P m = P j
  · exact Or.inr e2
  exfalso
  obtain ⟨a, a1, a2, _, ja⟩ := h.first_jump him (by omega)
  obtain ⟨b, b1, b2, _, jb⟩ := h.first_jump hmj (by omega)
  have hp := h.per i
  obtain ⟨d, d1, d2, _, jd⟩ := h.first_jump (show j ≤ i + (w + k) by omega) (by omega)
  exact h.no3 a b d (by omega) (by omega) (by omega) ja jb jd

/-- Lemma A: `P j - P i ∈ {0} ∪ [k, w] ∪ {c}`. -/
theorem lemmaA (h : Walk w k P) {i j : Nat} (hij : i ≤ j) (hj : j < i + (w + k)) :
    P j = P i ∨ (P i + k ≤ P j ∧ P j ≤ P i + w) ∨ P j = P i + (w + k) := by
  have h1 := h.mono_le hij
  have hp := h.per i
  have h2 := h.mono_le (show j ≤ i + (w + k) by omega)
  by_cases e1 : P j = P i
  · exact Or.inl e1
  by_cases e2 : P j = P i + (w + k)
  · exact Or.inr (Or.inr e2)
  refine Or.inr (Or.inl ?_)
  obtain ⟨a, a1, a2, a3, ja⟩ := h.first_jump hij (by omega)
  obtain ⟨a', a1', a2', a3', ja'⟩ :=
    h.first_jump (show j ≤ i + (w + k) by omega) (by omega)
  have c1 : P (a + 1) = P j := by
    have m1 := h.mono_le (show a + 1 ≤ j by omega)
    by_cases e : P (a + 1) = P j
    · exact e
    exfalso
    obtain ⟨b, b1, b2, _, jb⟩ := h.first_jump (show a + 1 ≤ j by omega) (by omega)
    exact h.no3 a b a' (by omega) (by omega) (by omega) ja jb ja'
  have c2 : P (a' + 1) = P i + (w + k) := by
    have m1 := h.mono_le (show a' + 1 ≤ i + (w + k) by omega)
    by_cases e : P (a' + 1) = P i + (w + k)
    · exact e
    exfalso
    obtain ⟨b, b1, b2, _, jb⟩ :=
      h.first_jump (show a' + 1 ≤ i + (w + k) by omega) (by omega)
    exact h.no3 a a' b (by omega) (by omega) (by omega) ja ja' jb
  have := h.hi (a + 1)
  have := h.lo a
  have := h.hi (a' + 1)
  have := h.lo a'
  omega

/-- Lemma B: if `γ = P j - P i ∈ [k, w]`, then for nested `i ≤ i' ≤ j' ≤ j`
the inner difference is `0` or `γ`. -/
theorem lemmaB (h : Walk w k P) (hk : 0 < k) {i i' j' j : Nat}
    (h1 : i ≤ i') (h2 : i' ≤ j') (h3 : j' ≤ j) (hj : j < i + (w + k))
    (_glo : P i + k ≤ P j) (ghi : P j ≤ P i + w) :
    P j' = P i' ∨ P j' + P i = P i' + P j := by
  have b1 := h.between (m := i') h1 (by omega) hj (by omega)
  have b2 := h.between (m := j') (by omega) h3 hj (by omega)
  have m := h.mono_le h2
  omega

end Walk
end Minimizers

namespace Minimizers

/-- Sanity check: `jumpCount P n` is the number of `j < n` with `P (j+1) ≠ P j`. -/
theorem jumpCount_eq_countP (P : Nat → Nat) (n : Nat) :
    jumpCount P n = (List.range n).countP (fun j => decide (P (j + 1) ≠ P j)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ← ih]
    by_cases h : P (n + 1) ≠ P n <;> simp [jumpCount, h]

end Minimizers
