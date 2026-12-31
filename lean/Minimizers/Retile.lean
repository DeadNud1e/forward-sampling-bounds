/-
Retiling of the ladder.

Pure combinatorics on words, no `w`, `k`: for `q, b0 ≥ 1`, `M ≥ 0` with `q (b0 + M) ≤ c - 1`
the multiset of contexts (words of length `c` read cyclically) of the `M + 1` ladder rings
`X_b = 0^(c - q b) (0^(q-1) 1)^b`, `b = b0 … b0 + M`, equals the multiset of contexts of the
`M` rings `Y_b = 0^(c - q - q b) (0^(q-1) 1)^b` of length `c - q`, `b = b0 … b0 + M - 1`,
together with those of one ring `Z = 0^(c - q b0) (0^(q-1) 1)^(b0 + M)` of length `c + q M`.

The context-preserving bijection is given by four explicit rules (`ctx_Y_low`, `ctx_Y_high`,
`ctx_Z_low`, `ctx_Z_high`); the equality of multisets is stated as: for every predicate `C`
on words of length `c`, the numbers of contexts satisfying `C` agree (`retile_count`).

Corollary for hitting sets (`retile_hit`, `ladderHit_retile`): a second proof of the ladder
theorem, using only the closed-walk bound `hitCount ≥ ⌈L / w⌉` (`closed_walk_ceil`), which is
proved here by direct counting (no potential `φ`).  No Mathlib.
-/
import Minimizers.HitSet

namespace Minimizers

open Classical

variable {α : Type}

/-! ### Comb rings -/

/-- The ring `z^(L - q b) (z^(q-1) o)^b` of length `L` as an `L`-periodic sequence: letter `o`
exactly at the positions `L - 1 - q t (mod L)`, `t < b`. -/
def combRing (L q b : Nat) (z o : α) (i : Nat) : α :=
  if ∃ t, t < b ∧ i % L = L - 1 - q * t then o else z

theorem ladderRing_eq_combRing (w k q b : Nat) (z o : α) :
    ladderRing w k q b z o = combRing (w + k) q b z o := rfl

theorem combRing_period (L q b : Nat) (z o : α) (i : Nat) :
    combRing L q b z o (i + L) = combRing L q b z o i := by
  simp [combRing]

theorem mod_eq_iff3 {L p x : Nat} (hx : x < L) (hp : p < 3 * L) :
    p % L = x ↔ p = x ∨ p = x + L ∨ p = x + 2 * L := by
  by_cases h1 : p < L
  · rw [Nat.mod_eq_of_lt h1]; omega
  · by_cases h2 : p < 2 * L
    · have e : p % L = p - L := by
        rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
      rw [e]; omega
    · have e : p % L = p - L - L := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [e]; omega

theorem mul_step (q : Nat) {s b : Nat} (h : s < b) : q * s + q ≤ q * b := by
  have := Nat.mul_le_mul_left q (show s + 1 ≤ b from h)
  rwa [Nat.mul_succ] at this

/-! ### The four rules of the bijection -/

/-- Context `i` of `Y_b` is context `i + q` of `X_b` when it starts at least `q` letters
before the comb (`i + q < c - q b`). -/
theorem ctx_Y_low (c q b : Nat) (z o : α) (hb : q * b + q + 1 ≤ c) (i t : Nat)
    (hi : i + q + q * b < c) (ht : t < c) :
    combRing (c - q) q b z o (i + t) = combRing c q b z o (i + q + t) := by
  apply ite_congr_iff
  constructor
  · rintro ⟨s, hs, e⟩
    have hm := mul_step q hs
    rw [mod_eq_iff3 (by omega) (by omega)] at e
    rcases e with e | e | e
    · exact ⟨s, hs, (mod_eq_iff3 (by omega) (by omega)).mpr (Or.inl (by omega))⟩
    · omega
    · omega
  · rintro ⟨s, hs, e⟩
    have hm := mul_step q hs
    rw [mod_eq_iff3 (by omega) (by omega)] at e
    rcases e with e | e | e
    · exact ⟨s, hs, (mod_eq_iff3 (by omega) (by omega)).mpr (Or.inl (by omega))⟩
    · omega
    · omega

/-- Context `i` of `Y_b` is context `i + q` of `X_{b+1}` when `c - q b ≤ i + q`. -/
theorem ctx_Y_high (c q b : Nat) (z o : α) (hb : q * b + q + 1 ≤ c) (i t : Nat)
    (hi1 : c ≤ i + q + q * b) (hi2 : i + q < c) (ht : t < c) :
    combRing (c - q) q b z o (i + t) = combRing c q (b + 1) z o (i + q + t) := by
  apply ite_congr_iff
  constructor
  · rintro ⟨s, hs, e⟩
    have hm := mul_step q hs
    have ms : q * (s + 1) = q * s + q := Nat.mul_succ q s
    rw [mod_eq_iff3 (by omega) (by omega)] at e
    rcases e with e | e | e
    · exact ⟨s, by omega, (mod_eq_iff3 (by omega) (by omega)).mpr (Or.inl (by omega))⟩
    · exact ⟨s + 1, by omega,
        (mod_eq_iff3 (by omega) (by omega)).mpr (Or.inr (Or.inl (by omega)))⟩
    · omega
  · rintro ⟨s, hs, e⟩
    rw [mod_eq_iff3 (by omega) (by omega)] at e
    rcases e with e | e | e
    · have hsb : s < b := Nat.lt_of_mul_lt_mul_left (a := q) (by omega)
      have hm := mul_step q hsb
      exact ⟨s, hsb, (mod_eq_iff3 (by omega) (by omega)).mpr (Or.inl (by omega))⟩
    · cases s with
      | zero => rw [Nat.mul_zero] at e; omega
      | succ s' =>
        have hsb : s' < b := by omega
        have hm := mul_step q hsb
        have ms : q * (s' + 1) = q * s' + q := Nat.mul_succ q s'
        exact ⟨s', hsb, (mod_eq_iff3 (by omega) (by omega)).mpr (Or.inr (Or.inl (by omega)))⟩
    · omega

/-- Context `q u + v` of `Z` (`u < M`, `v < q`) is context `v` of `X_{b0+u}`. -/
theorem ctx_Z_low (c q b0 u M : Nat) (z o : α) (hb : q * (b0 + M) + 1 ≤ c) (hu : u < M)
    (v t : Nat) (hv : v < q) (ht : t < c) :
    combRing (c + q * M) q (b0 + M) z o (q * u + v + t) = combRing c q (b0 + u) z o (v + t) := by
  obtain ⟨e, rfl⟩ : ∃ e, M = u + e := ⟨M - u, by omega⟩
  have f1 := Nat.mul_add q b0 (u + e)
  have f2 := Nat.mul_add q u e
  have f3 := Nat.mul_add q b0 u
  have he : q ≤ q * e := Nat.le_mul_of_pos_right q (by omega)
  apply ite_congr_iff
  constructor
  · rintro ⟨s, hs, ee⟩
    have hm := mul_step q hs
    rw [mod_eq_iff3 (by omega) (by omega)] at ee
    rcases ee with ee | ee | ee
    · by_cases hse : s < e
      · have := mul_step q hse
        omega
      · obtain ⟨d, rfl⟩ : ∃ d, s = e + d := ⟨s - e, by omega⟩
        have := Nat.mul_add q e d
        exact ⟨d, by omega, (mod_eq_iff3 (by omega) (by omega)).mpr (Or.inl (by omega))⟩
    · omega
    · omega
  · rintro ⟨s, hs, ee⟩
    have hm := mul_step q hs
    have := Nat.mul_add q e s
    rw [mod_eq_iff3 (by omega) (by omega)] at ee
    rcases ee with ee | ee | ee
    · exact ⟨e + s, by omega, (mod_eq_iff3 (by omega) (by omega)).mpr (Or.inl (by omega))⟩
    · omega
    · omega

/-- Context `q M + j` of `Z` (`j < c`) is context `j` of `X_{b0+u}`, where `b0 + u` is
`⌈(c - j) / q⌉` clamped to `[b0, b0 + M]`: `c - q b ≤ j` unless `b` is the largest index, and
`j < c - q b + q` unless `b` is the smallest. -/
theorem ctx_Z_high (c q b0 u M : Nat) (z o : α) (hb : q * (b0 + M) + 1 ≤ c) (hu : u ≤ M)
    (j t : Nat) (hj : j < c) (ht : t < c)
    (hlo : u = M ∨ c ≤ j + q * (b0 + u)) (hhi : u = 0 ∨ j + q * (b0 + u) < c + q) :
    combRing (c + q * M) q (b0 + M) z o (q * M + j + t) = combRing c q (b0 + u) z o (j + t) := by
  obtain ⟨e, rfl⟩ : ∃ e, M = u + e := ⟨M - u, by omega⟩
  have f1 := Nat.mul_add q b0 (u + e)
  have f2 := Nat.mul_add q u e
  have f3 := Nat.mul_add q b0 u
  apply ite_congr_iff
  constructor
  · rintro ⟨s, hs, ee⟩
    have hm := mul_step q hs
    rw [mod_eq_iff3 (by omega) (by omega)] at ee
    rcases ee with ee | ee | ee
    · have hs' : s < b0 + u := by
        rcases hlo with h | h
        · omega
        · exact Nat.lt_of_mul_lt_mul_left (a := q) (by omega)
      exact ⟨s, hs', (mod_eq_iff3 (by omega) (by omega)).mpr (Or.inl (by omega))⟩
    · rcases hhi with h | h
      · have hu0 : q * u = 0 := by rw [h]; rfl
        by_cases hse : s < e
        · have := mul_step q hse
          omega
        · obtain ⟨d, rfl⟩ : ∃ d, s = e + d := ⟨s - e, by omega⟩
          have := Nat.mul_add q e d
          have hd : d < b0 + u := by omega
          have := mul_step q hd
          exact ⟨d, hd, (mod_eq_iff3 (by omega) (by omega)).mpr (Or.inr (Or.inl (by omega)))⟩
      · omega
    · omega
  · rintro ⟨s, hs, ee⟩
    have hm := mul_step q hs
    have := Nat.mul_add q e s
    rw [mod_eq_iff3 (by omega) (by omega)] at ee
    rcases ee with ee | ee | ee
    · exact ⟨s, by omega, (mod_eq_iff3 (by omega) (by omega)).mpr (Or.inl (by omega))⟩
    · rcases hhi with h | h
      · have hu0 : q * u = 0 := by rw [h]; rfl
        exact ⟨e + s, by omega,
          (mod_eq_iff3 (by omega) (by omega)).mpr (Or.inr (Or.inl (by omega)))⟩
      · omega
    · omega

/-! ### Counting contexts on segments -/

theorem hitCount_add (C : (Nat → α) → Prop) (X : Nat → α) (a n : Nat) :
    hitCount C X (a + n) = hitCount C X a + hitCount C (fun i => X (a + i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : (fun t => X (a + n + t)) = (fun t => X (a + (n + t))) := by
      funext t; rw [Nat.add_assoc]
    show hitCount C X (a + n) + (if C (fun t => X (a + n + t)) then 1 else 0) =
      hitCount C X a + (hitCount C (fun i => X (a + i)) n +
        (if C (fun t => X (a + (n + t))) then 1 else 0))
    rw [e, ih, Nat.add_assoc]

theorem hitCount_congr {c : Nat} {C : (Nat → α) → Prop}
    (hloc : ∀ s t : Nat → α, (∀ i, i < c → s i = t i) → (C s ↔ C t)) {X X' : Nat → α}
    (n : Nat) (h : ∀ i, i < n → ∀ t, t < c → X (i + t) = X' (i + t)) :
    hitCount C X n = hitCount C X' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih' := ih (fun i hi => h i (by omega))
    have e : C (fun t => X (n + t)) ↔ C (fun t => X' (n + t)) :=
      hloc _ _ (fun t ht => h n (by omega) t ht)
    by_cases hC : C (fun t => X (n + t))
    · rw [hitCount_hit C X n hC, hitCount_hit C X' n (e.mp hC), ih']
    · rw [hitCount_miss C X n hC, hitCount_miss C X' n (fun x => hC (e.mpr x)), ih']

/-- Number of shifts `a ≤ j < a + n` whose context lies in `C`. -/
noncomputable def seg (C : (Nat → α) → Prop) (X : Nat → α) (a n : Nat) : Nat :=
  hitCount C (fun i => X (a + i)) n

theorem seg_congr {c : Nat} {C : (Nat → α) → Prop}
    (hloc : ∀ s t : Nat → α, (∀ i, i < c → s i = t i) → (C s ↔ C t)) {X X' : Nat → α}
    {a a' : Nat} (n : Nat) (h : ∀ i, i < n → ∀ t, t < c → X (a + i + t) = X' (a' + i + t)) :
    seg C X a n = seg C X' a' n :=
  hitCount_congr hloc n (fun i hi t ht => by
    show X (a + (i + t)) = X' (a' + (i + t))
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact h i hi t ht)

theorem seg_add (C : (Nat → α) → Prop) (X : Nat → α) (a n n' : Nat) :
    seg C X a (n + n') = seg C X a n + seg C X (a + n) n' := by
  have e : (fun i => X (a + (n + i))) = (fun i => X (a + n + i)) := by
    funext i; rw [Nat.add_assoc]
  have h := hitCount_add C (fun i => X (a + i)) n n'
  show hitCount C (fun i => X (a + i)) (n + n') =
    hitCount C (fun i => X (a + i)) n + hitCount C (fun i => X (a + n + i)) n'
  rw [← e]
  exact h

theorem hitCount_eq_seg (C : (Nat → α) → Prop) (X : Nat → α) (n : Nat) :
    hitCount C X n = seg C X 0 n := by
  have e : (fun i => X (0 + i)) = X := by
    funext i; rw [Nat.zero_add]
  show hitCount C X n = hitCount C (fun i => X (0 + i)) n
  rw [e]

/-! ### Finite sums -/

/-- `f 0 + … + f (n - 1)`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_ge {f : Nat → Nat} {m : Nat} (n : Nat) (h : ∀ u, u < n → m ≤ f u) :
    n * m ≤ sumTo f n := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
  | succ n ih =>
    have a := ih (fun u hu => h u (by omega))
    have b := h n (by omega)
    show (n + 1) * m ≤ sumTo f n + f n
    rw [Nat.succ_mul]; omega

theorem sumTo_le {f : Nat → Nat} {m : Nat} (n : Nat) (h : ∀ u, u < n → f u ≤ m) :
    sumTo f n ≤ n * m := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have a := ih (fun u hu => h u (by omega))
    have b := h n (by omega)
    show sumTo f n + f n ≤ (n + 1) * m
    rw [Nat.succ_mul]; omega

theorem retile_algebra (x y h e r a m : Nat → Nat) : ∀ M,
    (∀ u, u ≤ M → x u = h u + e u + r u) → (∀ u, u < M → y u = m u + r (u + 1)) →
    (∀ u, u < M → h u = a u + m u) →
    sumTo x (M + 1) =
      sumTo y M + (sumTo a M + h M + sumTo (fun u => e (u + 1)) M + e 0 + r 0) := by
  intro M
  induction M with
  | zero =>
    intro hx _ _
    have := hx 0 (Nat.le_refl 0)
    show 0 + x 0 = 0 + (0 + h 0 + 0 + e 0 + r 0)
    omega
  | succ M ih =>
    intro hx hy hh
    have i := ih (fun u hu => hx u (by omega)) (fun u hu => hy u (by omega))
      (fun u hu => hh u (by omega))
    have x1 := hx (M + 1) (Nat.le_refl _)
    have y1 := hy M (by omega)
    have h1 := hh M (by omega)
    show sumTo x (M + 1) + x (M + 1) = sumTo y M + y M +
      (sumTo a M + a M + h (M + 1) + (sumTo (fun u => e (u + 1)) M + e (M + 1)) + e 0 + r 0)
    omega

/-! ### Cutting the rings into segments -/

section Pieces
variable {c : Nat} {C : (Nat → α) → Prop}
  (hloc : ∀ s t : Nat → α, (∀ i, i < c → s i = t i) → (C s ↔ C t)) (q : Nat) (z o : α)

local notation "X[" b "]" => combRing c q b z o

theorem X_split (C : (Nat → α) → Prop) (b : Nat) (hb1 : 1 ≤ b) (hb : q * b + 1 ≤ c) :
    hitCount C X[b] c = seg C X[b] 0 (c - q * b) + seg C X[b] (c - q * b) q +
      seg C X[b] (c - q * b + q) (q * b - q) := by
  have hq : q ≤ q * b := Nat.le_mul_of_pos_right q (by omega)
  have e : c - q * b + q + (q * b - q) = c := by omega
  have s1 := seg_add C X[b] 0 (c - q * b + q) (q * b - q)
  have s2 := seg_add C X[b] 0 (c - q * b) q
  rw [e, Nat.zero_add] at s1
  rw [Nat.zero_add] at s2
  rw [hitCount_eq_seg, s1, s2]

theorem X_head_split (C : (Nat → α) → Prop) (b : Nat) (hb : q * b + q ≤ c) :
    seg C X[b] 0 (c - q * b) = seg C X[b] 0 q + seg C X[b] q (c - q * b - q) := by
  have s := seg_add C X[b] 0 q (c - q * b - q)
  have e : q + (c - q * b - q) = c - q * b := by omega
  rw [e, Nat.zero_add] at s
  exact s

include hloc in
theorem Y_split (b : Nat) (hb : q * b + q + 1 ≤ c) :
    hitCount C (combRing (c - q) q b z o) (c - q) =
      seg C X[b] q (c - q * b - q) +
        seg C X[b + 1] (c - q * (b + 1) + q) (q * (b + 1) - q) := by
  have ms : q * (b + 1) = q * b + q := Nat.mul_succ q b
  have e1 : c - q * (b + 1) + q = c - q * b := by omega
  have e2 : q * (b + 1) - q = q * b := by omega
  rw [e1, e2, hitCount_eq_seg]
  have s := seg_add C (combRing (c - q) q b z o) 0 (c - q * b - q) (q * b)
  have e : c - q * b - q + q * b = c - q := by omega
  rw [e, Nat.zero_add] at s
  rw [s]
  have p1 : seg C (combRing (c - q) q b z o) 0 (c - q * b - q) =
      seg C X[b] q (c - q * b - q) :=
    seg_congr hloc _ (fun i hi t ht => by
      have := ctx_Y_low c q b z o hb i t (by omega) ht
      rw [Nat.zero_add, Nat.add_comm q i]
      exact this)
  have p2 : seg C (combRing (c - q) q b z o) (c - q * b - q) (q * b) =
      seg C X[b + 1] (c - q * b) (q * b) :=
    seg_congr hloc _ (fun i hi t ht => by
      have := ctx_Y_high c q b z o hb (c - q * b - q + i) t (by omega) (by omega) ht
      have e3 : c - q * b - q + i + q = c - q * b + i := by omega
      rw [e3] at this
      exact this)
  rw [p1, p2]

variable (b0 M : Nat)

local notation "Z" => combRing (c + q * M) q (b0 + M) z o

include hloc in
theorem Z_low (hb : q * (b0 + M) + 1 ≤ c) : ∀ u, u ≤ M →
    hitCount C Z (q * u) = sumTo (fun u' => seg C X[b0 + u'] 0 q) u := by
  intro u
  induction u with
  | zero => intro _; rfl
  | succ u ih =>
    intro hu
    have ms : q * (u + 1) = q * u + q := Nat.mul_succ q u
    have p : seg C Z (q * u) q = seg C X[b0 + u] 0 q :=
      seg_congr hloc _ (fun v hv t ht => by
        have := ctx_Z_low c q b0 u M z o hb (by omega) v t hv ht
        rw [Nat.zero_add]
        exact this)
    rw [ms, hitCount_add, ih (by omega)]
    show _ + seg C Z (q * u) q = _ + seg C X[b0 + u] 0 q
    rw [p]

include hloc in
theorem Z_mid (hb : q * (b0 + M) + 1 ≤ c) :
    seg C Z (q * M) (c - q * (b0 + M)) = seg C X[b0 + M] 0 (c - q * (b0 + M)) :=
  seg_congr hloc _ (fun j hj t ht => by
    have := ctx_Z_high c q b0 M M z o hb (Nat.le_refl M) j t (by omega) ht (Or.inl rfl)
      (Or.inr (by omega))
    rw [Nat.zero_add]
    exact this)

include hloc in
theorem Z_high (hb1 : 1 ≤ b0) (hb : q * (b0 + M) + 1 ≤ c) : ∀ u, u ≤ M →
    seg C Z (q * M + (c - q * (b0 + u))) (q * (b0 + u)) =
      sumTo (fun u' => seg C X[b0 + (u' + 1)] (c - q * (b0 + (u' + 1))) q) u +
        seg C X[b0] (c - q * b0) q + seg C X[b0] (c - q * b0 + q) (q * b0 - q) := by
  have mm := Nat.mul_add q b0 M
  intro u
  induction u with
  | zero =>
    intro _
    show seg C Z (q * M + (c - q * b0)) (q * b0) =
      0 + seg C X[b0] (c - q * b0) q + seg C X[b0] (c - q * b0 + q) (q * b0 - q)
    have hq : q ≤ q * b0 := Nat.le_mul_of_pos_right q (by omega)
    have p : seg C Z (q * M + (c - q * b0)) (q * b0) = seg C X[b0] (c - q * b0) (q * b0) :=
      seg_congr hloc _ (fun i hi t ht => by
        have := ctx_Z_high c q b0 0 M z o hb (Nat.zero_le M) (c - q * b0 + i) t (by omega) ht
          (Or.inr (by show c ≤ c - q * b0 + i + q * b0; omega)) (Or.inl rfl)
        rw [Nat.add_assoc (q * M)]
        exact this)
    have s := seg_add C X[b0] (c - q * b0) q (q * b0 - q)
    have e : q + (q * b0 - q) = q * b0 := by omega
    rw [e] at s
    rw [p, s]; omega
  | succ u ih =>
    intro hu
    have ms : q * (b0 + (u + 1)) = q * (b0 + u) + q := Nat.mul_succ q (b0 + u)
    have hbu := Nat.mul_le_mul_left q (show b0 + (u + 1) ≤ b0 + M by omega)
    have s := seg_add C Z (q * M + (c - q * (b0 + (u + 1)))) q (q * (b0 + u))
    have e1 : q + q * (b0 + u) = q * (b0 + (u + 1)) := by omega
    have e2 : q * M + (c - q * (b0 + (u + 1))) + q = q * M + (c - q * (b0 + u)) := by omega
    rw [e1, e2] at s
    have p : seg C Z (q * M + (c - q * (b0 + (u + 1)))) q =
        seg C X[b0 + (u + 1)] (c - q * (b0 + (u + 1))) q :=
      seg_congr hloc _ (fun i hi t ht => by
        have := ctx_Z_high c q b0 (u + 1) M z o hb hu (c - q * (b0 + (u + 1)) + i) t
          (by omega) ht (Or.inr (by omega)) (Or.inr (by omega))
        rw [Nat.add_assoc (q * M)]
        exact this)
    rw [s, ih (by omega), p]
    show _ = sumTo (fun u' => seg C X[b0 + (u' + 1)] (c - q * (b0 + (u' + 1))) q) u +
      seg C X[b0 + (u + 1)] (c - q * (b0 + (u + 1))) q + _ + _
    omega

include hloc in
theorem Z_total (hb1 : 1 ≤ b0) (hb : q * (b0 + M) + 1 ≤ c) :
    hitCount C Z (c + q * M) =
      sumTo (fun u => seg C X[b0 + u] 0 q) M + seg C X[b0 + M] 0 (c - q * (b0 + M)) +
        sumTo (fun u => seg C X[b0 + (u + 1)] (c - q * (b0 + (u + 1))) q) M +
        seg C X[b0] (c - q * b0) q + seg C X[b0] (c - q * b0 + q) (q * b0 - q) := by
  have e : q * M + ((c - q * (b0 + M)) + q * (b0 + M)) = c + q * M := by omega
  have h0 := hitCount_add C Z (q * M) ((c - q * (b0 + M)) + q * (b0 + M))
  rw [e] at h0
  have h1 := Z_low hloc q z o b0 M hb M (Nat.le_refl M)
  have h2 := Z_mid hloc q z o b0 M hb
  have h3 := Z_high hloc q z o b0 M hb1 hb M (Nat.le_refl M)
  have h4 := seg_add C Z (q * M) (c - q * (b0 + M)) (q * (b0 + M))
  rw [h0, h1]
  show _ + seg C Z (q * M) (c - q * (b0 + M) + q * (b0 + M)) = _
  rw [h4, h2, h3]; omega

end Pieces

/-- **Retiling of the ladder.**  For every predicate `C` on words of length `c`: the number
of contexts in `C` on the rings `X_{b0}, …, X_{b0+M}` equals the number on the rings
`Y_{b0}, …, Y_{b0+M-1}` (length `c - q`) plus the number on the ring `Z` (length `c + q M`).
Equivalently, the two multisets of contexts coincide. -/
theorem retile_count {c : Nat} {C : (Nat → α) → Prop}
    (hloc : ∀ s t : Nat → α, (∀ i, i < c → s i = t i) → (C s ↔ C t))
    (q b0 M : Nat) (z o : α) (hb0 : 1 ≤ b0) (hB : q * (b0 + M) + 1 ≤ c) :
    sumTo (fun u => hitCount C (combRing c q (b0 + u) z o) c) (M + 1) =
      sumTo (fun u => hitCount C (combRing (c - q) q (b0 + u) z o) (c - q)) M +
        hitCount C (combRing (c + q * M) q (b0 + M) z o) (c + q * M) := by
  rw [Z_total hloc q z o b0 M hb0 hB]
  have hx : ∀ u, u ≤ M → q * (b0 + u) + 1 ≤ c := by
    intro u hu
    have := Nat.mul_le_mul_left q (show b0 + u ≤ b0 + M by omega)
    omega
  have hy : ∀ u, u < M → q * (b0 + u) + q + 1 ≤ c := by
    intro u hu
    have := mul_step q (show b0 + u < b0 + M by omega)
    omega
  have key := retile_algebra
    (fun u => hitCount C (combRing c q (b0 + u) z o) c)
    (fun u => hitCount C (combRing (c - q) q (b0 + u) z o) (c - q))
    (fun u => seg C (combRing c q (b0 + u) z o) 0 (c - q * (b0 + u)))
    (fun u => seg C (combRing c q (b0 + u) z o) (c - q * (b0 + u)) q)
    (fun u => seg C (combRing c q (b0 + u) z o) (c - q * (b0 + u) + q) (q * (b0 + u) - q))
    (fun u => seg C (combRing c q (b0 + u) z o) 0 q)
    (fun u => seg C (combRing c q (b0 + u) z o) q (c - q * (b0 + u) - q))
    M
    (fun u hu => X_split q z o C (b0 + u) (by omega) (hx u hu))
    (fun u hu => Y_split hloc q z o (b0 + u) (hy u hu))
    (fun u hu => X_head_split q z o C (b0 + u) (by have := hy u hu; omega))
  rw [key]
  show _ + (_ + _ + _ + seg C (combRing c q b0 z o) (c - q * b0) q +
    seg C (combRing c q b0 z o) (c - q * b0 + q) (q * b0 - q)) = _
  omega

/-! ### Closed walks -/

variable {w k : Nat}

theorem hitCount_le_succ (C : (Nat → α) → Prop) (X : Nat → α) (n : Nat) :
    hitCount C X n ≤ hitCount C X (n + 1) := by
  by_cases h : C (fun t => X (n + t))
  · rw [hitCount_hit C X n h]; omega
  · rw [hitCount_miss C X n h]; exact Nat.le_refl _

theorem hitCount_mono_add (C : (Nat → α) → Prop) (X : Nat → α) (n d : Nat) :
    hitCount C X n ≤ hitCount C X (n + d) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have := hitCount_le_succ C X (n + d)
    show hitCount C X n ≤ hitCount C X (n + d + 1)
    omega

/-- Every `w` consecutive shifts contain a word of the hitting set. -/
theorem hit_window (H : HitSet α w k) (X : Nat → α) (j : Nat) :
    hitCount H.C X j + 1 ≤ hitCount H.C X (j + w) := by
  obtain ⟨i, hi, hC⟩ := H.hit (fun n => X (j + n))
  have e : (fun n => X (j + (i + n))) = (fun t => X (j + i + t)) := by
    funext n; rw [Nat.add_assoc]
  have hC' : H.C (fun t => X (j + i + t)) := by
    rw [← e]; exact hC
  have h1 := hitCount_hit H.C X (j + i) hC'
  have h2 := hitCount_mono_add H.C X (j + i + 1) (w - i - 1)
  have h3 := hitCount_mono_add H.C X j i
  have e2 : j + i + 1 + (w - i - 1) = j + w := by omega
  rw [e2] at h2
  omega

theorem hitCount_mul_ge (H : HitSet α w k) (X : Nat → α) (t : Nat) :
    t ≤ hitCount H.C X (t * w) := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have := hit_window H X (t * w)
    rw [Nat.succ_mul]; omega

theorem hitCount_mul_period (C : (Nat → α) → Prop) {X : Nat → α} {L : Nat}
    (hX : ∀ i, X (i + L) = X i) (t : Nat) :
    hitCount C X (t * L) = t * hitCount C X L := by
  induction t with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]; rfl
  | succ t ih => rw [Nat.succ_mul, Nat.succ_mul, hitCount_period C hX, ih]

/-- **Closed walks.**  A sequence of period `L` has at least `L / w` shifts `j < L` (counted
with multiplicity) whose context lies in the hitting set. -/
theorem closed_walk (H : HitSet α w k) {X : Nat → α} {L : Nat} (hX : ∀ i, X (i + L) = X i) :
    L ≤ w * hitCount H.C X L := by
  have a := hitCount_mul_ge H X L
  have b := hitCount_mul_period H.C hX w
  rw [Nat.mul_comm L w] at a
  omega

theorem closed_walk_ceil (H : HitSet α w k) {X : Nat → α} {L : Nat}
    (hX : ∀ i, X (i + L) = X i) : (L + w - 1) / w ≤ hitCount H.C X L := by
  have hw : 1 ≤ w := by
    obtain ⟨i, hi, _⟩ := H.hit X
    omega
  have h := closed_walk H hX
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul, Nat.mul_comm]
  omega

/-! ### The ladder theorem again -/

/-- Sum of the numbers of words of a hitting set on `M + 1` consecutive ladder rings. -/
theorem retile_hit (H : HitSet α w k) (q b0 M : Nat) (z o : α) (hb0 : 1 ≤ b0)
    (hB : q * (b0 + M) + 1 ≤ w + k) :
    M * ((w + k - q + w - 1) / w) + (w + k + q * M + w - 1) / w ≤
      sumTo (fun u => H.count (ladderRing w k q (b0 + u) z o)) (M + 1) := by
  have key := retile_count (c := w + k) H.loc q b0 M z o hb0 hB
  have hY := sumTo_ge
    (f := fun u => hitCount H.C (combRing (w + k - q) q (b0 + u) z o) (w + k - q))
    (m := (w + k - q + w - 1) / w) M
    (fun u _ => closed_walk_ceil H (combRing_period (w + k - q) q (b0 + u) z o))
  have hZ := closed_walk_ceil H (combRing_period (w + k + q * M) q (b0 + M) z o)
  show _ ≤ sumTo (fun u => hitCount H.C (combRing (w + k) q (b0 + u) z o) (w + k)) (M + 1)
  rw [key]
  omega

/-- Second proof of `ladderHit` (for `b ≥ 1`), by retiling. -/
theorem ladderHit_retile (H : HitSet α w k) (q b m s : Nat) (z o : α)
    (hq : 1 ≤ q) (hb : 1 ≤ b) (hqs : q + s < w) (hc : w + k + s = m * w)
    (hB : b + (s / q + 2) - 1 ≤ (w + k - 1) / q) :
    ¬ ∀ j, j < s / q + 2 → H.count (ladderRing w k q (b + j) z o) ≤ m := by
  intro hopt
  have hmul : (b + (s / q + 2) - 1) * q ≤ w + k - 1 :=
    (Nat.le_div_iff_mul_le hq).mp hB
  have hlt : s < q * (s / q + 1) := Nat.lt_mul_div_succ s hq
  generalize s / q = M0 at hmul hlt hopt
  have e : b + (M0 + 2) - 1 = b + (M0 + 1) := by omega
  rw [e, Nat.mul_comm] at hmul
  have low := retile_hit H q b (M0 + 1) z o hb (by omega)
  have up := sumTo_le (f := fun u => H.count (ladderRing w k q (b + u) z o)) (m := m)
    (M0 + 1 + 1) (fun u hu => hopt u hu)
  have m1 : m ≤ (w + k - q + w - 1) / w :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have m2 : m + 1 ≤ (w + k + q * (M0 + 1) + w - 1) / w :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.succ_mul]; omega)
  have m3 := Nat.mul_le_mul_left (M0 + 1) m1
  have m4 : (M0 + 1 + 1) * m = (M0 + 1) * m + m := Nat.succ_mul (M0 + 1) m
  omega

end Minimizers
