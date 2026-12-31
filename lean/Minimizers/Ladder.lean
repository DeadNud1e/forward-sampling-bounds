/-
Theorem 1 (ladders), for forward sampling schemes over any alphabet.
-/
import Minimizers.Core

namespace Minimizers

/-- A forward scheme with window count `w` and k-mer length `k`.
A window is a string of `c - 1 = w + k - 1` letters.  We model it as the first `c - 1` letters
of an infinite sequence (`loc`): `f` returns the sampled position `< w` (`bound`), and
sliding the window by one letter moves the sample back by at most one (`fwd`). -/
structure Scheme (α : Type) (w k : Nat) where
  f : (Nat → α) → Nat
  loc : ∀ s t : Nat → α, (∀ i, i < w + k - 1 → s i = t i) → f s = f t
  bound : ∀ s, f s < w
  fwd : ∀ s : Nat → α, f s ≤ f (fun i => s (i + 1)) + 1

variable {α : Type} {w k : Nat}

/-- Absolute sampled position `P(j) = j + f(window j)` on the ring `X`. -/
def Scheme.pos (S : Scheme α w k) (X : Nat → α) (j : Nat) : Nat :=
  j + S.f (fun i => X (j + i))

/-- Number of charged shifts of the ring `X`: positions `j < c` with `P (j+1) ≠ P j`,
i.e. `f(W') ≠ f(W) - 1` for the length-`c` string starting at letter `j`. -/
def Scheme.charges (S : Scheme α w k) (X : Nat → α) : Nat :=
  jumpCount (S.pos X) (w + k)

theorem Scheme.pos_succ (S : Scheme α w k) (X : Nat → α) (j : Nat) :
    S.pos X j ≤ S.pos X (j + 1) := by
  have h := S.fwd (fun i => X (j + i))
  have e : (fun i => (fun i => X (j + i)) (i + 1)) = (fun i => X (j + 1 + i)) := by
    funext i
    show X (j + (i + 1)) = X (j + 1 + i)
    congr 1; omega
  rw [e] at h
  show j + S.f (fun i => X (j + i)) ≤ j + 1 + S.f (fun i => X (j + 1 + i))
  omega

theorem Scheme.pos_period (S : Scheme α w k) {X : Nat → α}
    (hX : ∀ i, X (i + (w + k)) = X i) (j : Nat) :
    S.pos X (j + (w + k)) = S.pos X j + (w + k) := by
  have e : (fun i => X (j + (w + k) + i)) = (fun i => X (j + i)) := by
    funext i
    have : j + (w + k) + i = j + i + (w + k) := by omega
    rw [this, hX]
  show j + (w + k) + S.f (fun i => X (j + (w + k) + i)) = j + S.f (fun i => X (j + i)) + (w + k)
  rw [e]; omega

/-- The walk of a periodic ring with at most two charges. -/
theorem Scheme.walk (S : Scheme α w k) {X : Nat → α}
    (hX : ∀ i, X (i + (w + k)) = X i) (hopt : S.charges X ≤ 2) : Walk w k (S.pos X) :=
  Walk.of_jumpCount (S.pos_succ X) (fun _ => Nat.le_add_right _ _)
    (fun j => Nat.add_lt_add_left (S.bound _) j) (S.pos_period hX) hopt

/-- Lemma C: equal windows give equal relative positions. -/
theorem Scheme.pos_of_window_eq (S : Scheme α w k) {X Y : Nat → α} {i i' : Nat}
    (h : ∀ t, t < w + k - 1 → X (i + t) = Y (i' + t)) :
    S.pos X i + i' = S.pos Y i' + i := by
  have := S.loc (fun t => X (i + t)) (fun t => Y (i' + t)) h
  show i + S.f (fun t => X (i + t)) + i' = i' + S.f (fun t => Y (i' + t)) + i
  omega

/-! ### The ladder rings -/

/-- The ring `X_b = z^(c - q b) (z^(q-1) o)^b` with `c = w + k`, as a `c`-periodic sequence:
letter `o` exactly at the positions `c - 1 - q t (mod c)`, `t < b`. -/
def ladderRing (w k q b : Nat) (z o : α) (i : Nat) : α :=
  if ∃ t, t < b ∧ i % (w + k) = w + k - 1 - q * t then o else z

theorem ladderRing_period (w k q b : Nat) (z o : α) (i : Nat) :
    ladderRing w k q b z o (i + (w + k)) = ladderRing w k q b z o i := by
  simp [ladderRing]

theorem ite_congr_iff {p p' : Prop} [Decidable p] [Decidable p'] (h : p ↔ p') (a b : α) :
    (if p then a else b) = (if p' then a else b) := by
  by_cases hp : p
  · have hq := h.mp hp
    simp [hp, hq]
  · have hq : ¬ p' := fun x => hp (h.mpr x)
    simp [hp, hq]

theorem mod_cases {c j : Nat} (h : j < 2 * c) :
    (j < c ∧ j % c = j) ∨ (c ≤ j ∧ j % c = j - c) := by
  by_cases hj : j < c
  · exact Or.inl ⟨hj, Nat.mod_eq_of_lt hj⟩
  · refine Or.inr ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

/-- Step 2, first shared window: window `A = c - q b` of `X_b` equals window `A` of `X_{b+1}`. -/
theorem ladder_window1 (w k q b : Nat) (z o : α)
    (hb : q * b + q + 1 ≤ w + k) (t : Nat) (ht : t < w + k - 1) :
    ladderRing w k q b z o (w + k - q * b + t) =
      ladderRing w k q (b + 1) z o (w + k - q * b + t) := by
  apply ite_congr_iff
  constructor
  · rintro ⟨s, hs, e⟩
    exact ⟨s, by omega, e⟩
  · rintro ⟨s, hs, e⟩
    by_cases hsb : s = b
    · subst hsb
      exfalso
      rcases mod_cases (c := w + k) (j := w + k - q * s + t) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        <;> omega
    · exact ⟨s, by omega, e⟩

/-- Step 2, second shared window: window `q` of `X_b` equals window `0` of `X_{b+1}`. -/
theorem ladder_window2 (w k q b : Nat) (z o : α)
    (hb : q * b + q + 1 ≤ w + k) (t : Nat) (ht : t < w + k - 1) :
    ladderRing w k q b z o (q + t) = ladderRing w k q (b + 1) z o (0 + t) := by
  apply ite_congr_iff
  have e0 : (0 + t) % (w + k) = t := by
    rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
  rw [e0]
  constructor
  · rintro ⟨s, hs, e⟩
    have m1 : q * (s + 1) ≤ q * b := Nat.mul_le_mul_left q hs
    have m2 : q * (s + 1) = q * s + q := Nat.mul_succ q s
    refine ⟨s + 1, by omega, ?_⟩
    rcases mod_cases (c := w + k) (j := q + t) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · rintro ⟨s, hs, e⟩
    cases s with
    | zero => simp at e; omega
    | succ s =>
      have m1 : q * (s + 1) ≤ q * b := Nat.mul_le_mul_left q (by omega)
      have m2 : q * (s + 1) = q * s + q := Nat.mul_succ q s
      refine ⟨s, by omega, ?_⟩
      rw [Nat.mod_eq_of_lt (by omega)]
      omega

section Chain
variable (S : Scheme α w k) (q : Nat) (z o : α)

local notation "P[" b "]" => Scheme.pos S (ladderRing w k q b z o)

/-- Step 3 (Lemma C on the two shared windows). -/
theorem ladder_shared (b : Nat) (hb : q * b + q + 1 ≤ w + k) :
    P[b + 1] (w + k - q * b) = P[b] (w + k - q * b) ∧ P[b + 1] 0 + q = P[b] q := by
  have h1 := S.pos_of_window_eq (ladder_window1 w k q b z o hb)
  have h2 := S.pos_of_window_eq (ladder_window2 w k q b z o hb)
  omega

/-- If `X_b` and `X_{b+1}` are both optimal, then `δ_b ∈ [k, w]` and `γ_{b+1} ≤ w`. -/
theorem ladder_step (hq : 1 ≤ q) (hqk : q < k) (b : Nat) (hb1 : 1 ≤ b)
    (hb : q * b + q + 1 ≤ w + k)
    (h0 : S.charges (ladderRing w k q b z o) ≤ 2)
    (h1 : S.charges (ladderRing w k q (b + 1) z o) ≤ 2) :
    P[b] q + k ≤ P[b] (w + k - q * b) ∧
      P[b + 1] (w + k - q * b) ≤ P[b + 1] 0 + w := by
  have W0 := S.walk (ladderRing_period w k q b z o) h0
  have W1 := S.walk (ladderRing_period w k q (b + 1) z o) h1
  have hqb : q * 1 ≤ q * b := Nat.mul_le_mul_left q hb1
  have a0 := W0.lemmaA (i := q) (j := w + k - q * b) (by omega) (by omega)
  have a1 := W1.lemmaA (i := 0) (j := w + k - q * b) (by omega) (by omega)
  obtain ⟨e1, e2⟩ := ladder_shared S q z o b hb
  omega

/-- Step 4: along a run of optimal rings `X_b, …, X_{b+m+1}`, `γ_{b+m+1} ≥ k + (m+1) q`. -/
theorem ladder_chain (hq : 1 ≤ q) (hqk : q < k) (b : Nat) (hb1 : 1 ≤ b) (m : Nat)
    (hopt : ∀ j, j ≤ m + 1 → S.charges (ladderRing w k q (b + j) z o) ≤ 2)
    (hb : q * (b + m) + q + 1 ≤ w + k) :
    P[b + m + 1] 0 + k + q * (m + 1) ≤ P[b + m + 1] (w + k - q * (b + m)) ∧
      P[b + m + 1] (w + k - q * (b + m)) ≤ P[b + m + 1] 0 + w := by
  induction m with
  | zero =>
    simp only [Nat.add_zero, Nat.zero_add] at hb ⊢
    have st := ladder_step S q z o hq hqk b hb1 hb (hopt 0 (by omega)) (hopt 1 (by omega))
    obtain ⟨e1, e2⟩ := ladder_shared S q z o b hb
    have : q * 1 = q := Nat.mul_one q
    exact ⟨by omega, st.2⟩
  | succ m ih =>
    have ms : q * (b + m + 1) = q * (b + m) + q := Nat.mul_succ q (b + m)
    have ms' : q * (m + 1 + 1) = q * (m + 1) + q := Nat.mul_succ q (m + 1)
    have hb' : q * (b + m + 1) + q + 1 ≤ w + k := hb
    obtain ⟨g1, g2⟩ := ih (fun j hj => hopt j (by omega)) (by omega)
    have hR : S.charges (ladderRing w k q (b + m + 1) z o) ≤ 2 := hopt (m + 1) (by omega)
    have hR1 : S.charges (ladderRing w k q (b + m + 1 + 1) z o) ≤ 2 := hopt (m + 2) (by omega)
    have W := S.walk (ladderRing_period w k q (b + m + 1) z o) hR
    have hqb : q * 1 ≤ q * (b + m) := Nat.mul_le_mul_left q (by omega)
    have lB := W.lemmaB (by omega) (i := 0) (i' := q) (j' := w + k - q * (b + m + 1))
      (j := w + k - q * (b + m)) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have st := ladder_step S q z o hq hqk (b + m + 1) (by omega) hb' hR hR1
    obtain ⟨e1, e2⟩ := ladder_shared S q z o (b + m + 1) hb'
    show P[b + m + 1 + 1] 0 + k + q * (m + 1 + 1) ≤
        P[b + m + 1 + 1] (w + k - q * (b + m + 1)) ∧
      P[b + m + 1 + 1] (w + k - q * (b + m + 1)) ≤ P[b + m + 1 + 1] 0 + w
    omega

end Chain

/-- **Theorem 1 (ladder with step `q`).**  Let `2 ≤ k ≤ w`, `1 ≤ q < k`, `c = w + k`,
`n = ⌊(w - k)/q⌋ + 2`, and `B = ⌊(c - 1)/q⌋`.  For `1 ≤ b` with `b + n - 1 ≤ B`, no forward
scheme has at most two charges on each of the `n` consecutive ladder rings
`X_b, …, X_{b+n-1}`. -/
theorem ladder (S : Scheme α w k) (q b : Nat) (z o : α)
    (_hk : 2 ≤ k) (hkw : k ≤ w) (hq : 1 ≤ q) (hqk : q < k) (hb1 : 1 ≤ b)
    (hB : b + ((w - k) / q + 2) - 1 ≤ (w + k - 1) / q) :
    ¬ ∀ m, m < (w - k) / q + 2 → S.charges (ladderRing w k q (b + m) z o) ≤ 2 := by
  intro hopt
  have hmul : (b + ((w - k) / q + 2) - 1) * q ≤ w + k - 1 :=
    (Nat.le_div_iff_mul_le hq).mp hB
  have hlt : w - k < q * ((w - k) / q + 1) := Nat.lt_mul_div_succ (w - k) hq
  generalize (w - k) / q = M at hmul hlt hopt
  have e : b + (M + 2) - 1 = b + M + 1 := by omega
  rw [e, Nat.mul_comm, Nat.mul_succ] at hmul
  have hc := ladder_chain S q z o hq hqk b hb1 M
    (fun j hj => hopt j (by omega)) (by omega)
  omega

/-- Step 5: the theorem is not vacuous — the ladder has at least `n` rings
(`b = 1` satisfies the hypothesis of `ladder`). -/
theorem ladder_nonempty (w k q : Nat) (hkw : k ≤ w) (hq : 1 ≤ q) (hqk : q < k) :
    (w - k) / q + 2 ≤ (w + k - 1) / q := by
  have h : (w - k + q * 2) / q ≤ (w + k - 1) / q := Nat.div_le_div_right (by omega)
  rw [Nat.add_mul_div_left _ _ hq] at h
  exact h

end Minimizers
