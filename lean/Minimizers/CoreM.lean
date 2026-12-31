/-
Abstract part for rings with at most `m` charges (Lemmas A′ and B′).
Instead of the steps of the walk we use the "defect" `w * jumpCount P j - P j`,
which is non-decreasing and grows by at most `s = m w - c` over a period.  No Mathlib.
-/
import Minimizers.Core

namespace Minimizers

theorem jumpCount_zero (P : Nat → Nat) : jumpCount P 0 = 0 := rfl

/-- `w u < w v + w` implies `u ≤ v`. -/
theorem le_of_mul_lt_mul_add {w u v : Nat} (h : w * u < w * v + w) : u ≤ v := by
  apply Nat.le_of_not_lt
  intro hlt
  have h1 : w * (v + 1) ≤ w * u := Nat.mul_le_mul_left w hlt
  have h2 : w * (v + 1) = w * v + w := Nat.mul_succ w v
  omega

/-- The defect is non-decreasing: every jump has size at most `w`. -/
theorem defect_mono_add {w : Nat} {P : Nat → Nat}
    (mono : ∀ j, P j ≤ P (j + 1)) (lo : ∀ j, j ≤ P j) (hi : ∀ j, P j < j + w)
    (i d : Nat) :
    P (i + d) + w * jumpCount P i ≤ P i + w * jumpCount P (i + d) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have h1 := hi (i + d + 1)
    have h2 := lo (i + d)
    have h3 := mono (i + d)
    show P (i + d + 1) + w * jumpCount P i ≤ P i + w * jumpCount P (i + d + 1)
    by_cases hj : P (i + d + 1) = P (i + d)
    · have e0 : jumpCount P (i + d + 1) = jumpCount P (i + d) := by
        simp [jumpCount, hj]
      rw [e0]
      omega
    · rw [jumpCount_jump P hj, Nat.mul_add, Nat.mul_one]
      omega

theorem defect_mono {w : Nat} {P : Nat → Nat}
    (mono : ∀ j, P j ≤ P (j + 1)) (lo : ∀ j, j ≤ P j) (hi : ∀ j, P j < j + w)
    {i j : Nat} (hij : i ≤ j) :
    P j + w * jumpCount P i ≤ P i + w * jumpCount P j := by
  have := defect_mono_add mono lo hi i (j - i)
  have e : i + (j - i) = j := by omega
  rwa [e] at this

/-- Over less than a period the defect grows by at most `s`, where `c + s = m w` and the
walk has at most `m` jumps per period. -/
theorem defect_upper {w c m s : Nat} {P : Nat → Nat}
    (mono : ∀ j, P j ≤ P (j + 1)) (lo : ∀ j, j ≤ P j) (hi : ∀ j, P j < j + w)
    (per : ∀ j, P (j + c) = P j + c) (cnt : jumpCount P c ≤ m) (hc : c + s = m * w)
    {i j : Nat} (_hij : i ≤ j) (hj : j ≤ i + c) :
    P i + w * jumpCount P j ≤ P j + w * jumpCount P i + s := by
  have h1 := defect_mono mono lo hi hj
  have h2 := jumpCount_period P c per i
  have h3 := per i
  have h4 : w * jumpCount P c ≤ w * m := Nat.mul_le_mul_left w cnt
  have h5 : w * m = m * w := Nat.mul_comm w m
  rw [h2, Nat.mul_add, h3] at h1
  omega

/-- **Lemma A′.**  For `i ≤ j ≤ i + c`, with `t` the number of jumps in `[i, j)`,
`P j - P i` lies in the band `[t w - s, t w]`. -/
theorem lemmaA' {w c m s : Nat} {P : Nat → Nat}
    (mono : ∀ j, P j ≤ P (j + 1)) (lo : ∀ j, j ≤ P j) (hi : ∀ j, P j < j + w)
    (per : ∀ j, P (j + c) = P j + c) (cnt : jumpCount P c ≤ m) (hc : c + s = m * w)
    {i j : Nat} (hij : i ≤ j) (hj : j ≤ i + c) :
    P j ≤ P i + w * (jumpCount P j - jumpCount P i) ∧
      P i + w * (jumpCount P j - jumpCount P i) ≤ P j + s := by
  have h1 := defect_mono mono lo hi hij
  have h2 := defect_upper mono lo hi per cnt hc hij hj
  have h3 : w * jumpCount P i ≤ w * jumpCount P j :=
    Nat.mul_le_mul_left w (jumpCount_le P hij)
  rw [Nat.mul_sub]
  omega

/-- **Lemma B′.**  For nested `i ≤ i' ≤ j' ≤ j` the defect gained on the inner segment is at
most the defect gained on the outer one (so the offset `o` in its band is at least as large). -/
theorem lemmaB' {w : Nat} {P : Nat → Nat}
    (mono : ∀ j, P j ≤ P (j + 1)) (lo : ∀ j, j ≤ P j) (hi : ∀ j, P j < j + w)
    {i i' j' j : Nat} (h1 : i ≤ i') (h3 : j' ≤ j) :
    (P i' + w * jumpCount P j') + (P j + w * jumpCount P i) ≤
      (P j' + w * jumpCount P i') + (P i + w * jumpCount P j) := by
  have a := defect_mono mono lo hi h1
  have b := defect_mono mono lo hi h3
  omega

end Minimizers
