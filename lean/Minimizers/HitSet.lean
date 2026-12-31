/-
Ladders for universal hitting sets (Theorem L).

A `(w, c)`-hitting set, `c = w + k`, is a set `C` of words of length `c` such that every `w`
consecutive `c`-mers of any sequence contain a word of `C`.  We show that Theorem 1′
(`ladderM`) holds for such sets: with `c + s = m w`, `q + s < w`, no hitting set has at most
`m` words on each of `⌊s/q⌋ + 2` consecutive ladder rings.  The charged contexts of a
scheme form a hitting set, so `ladderM` is a corollary (`ladderM_of_hitSet`);
forwardness of the scheme is not used at all.

Key idea: `φ(W)` = length of the longest run of consecutive unhit `c`-mers ending at the
window `W` (a word of length `c - 1`).  It depends on the window only, is at most `w - 1`,
and grows by at least one across every unhit `c`-mer.  Then `Q(j) = j + (w - 1 - φ(window j))`
plays the role of the walk `P` of a scheme: `Q (j+1) ≤ Q j + w · [c-mer j is hit]`.
No Mathlib.
-/
import Minimizers.LadderM

namespace Minimizers

open Classical

theorem ite_pos' {p : Prop} [Decidable p] {β : Type} {a b : β} (h : p) :
    (if p then a else b) = a := by simp [h]

theorem ite_neg' {p : Prop} [Decidable p] {β : Type} {a b : β} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

/-! ### Greatest witness below a bound -/

/-- The greatest `t ≤ n` with `p t`, or `0` if there is none. -/
noncomputable def greatest (p : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 => if p (n + 1) then n + 1 else greatest p n

theorem greatest_le (p : Nat → Prop) (n : Nat) : greatest p n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    show (if p (n + 1) then n + 1 else greatest p n) ≤ n + 1
    by_cases h : p (n + 1)
    · rw [ite_pos' h]; exact Nat.le_refl _
    · rw [ite_neg' h]; omega

theorem greatest_spec (p : Nat → Prop) (h0 : p 0) (n : Nat) : p (greatest p n) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    show p (if p (n + 1) then n + 1 else greatest p n)
    by_cases h : p (n + 1)
    · rw [ite_pos' h]; exact h
    · rw [ite_neg' h]; exact ih

theorem le_greatest (p : Nat → Prop) {t n : Nat} (ht : p t) (htn : t ≤ n) :
    t ≤ greatest p n := by
  induction n with
  | zero =>
    have : t = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ n ih =>
    show t ≤ (if p (n + 1) then n + 1 else greatest p n)
    by_cases h : p (n + 1)
    · rw [ite_pos' h]; exact htn
    · rw [ite_neg' h]
      by_cases e : t = n + 1
      · subst e; exact absurd ht h
      · exact ih (by omega)

/-! ### Hitting sets -/

/-- A universal hitting set for parameters `w`, `c = w + k`: a set `C` of words of length `c`
(modelled as a predicate on sequences depending on the first `c` letters only, `loc`) that
meets every `w` consecutive `c`-mers of every sequence (`hit`). -/
structure HitSet (α : Type) (w k : Nat) where
  C : (Nat → α) → Prop
  loc : ∀ s t : Nat → α, (∀ i, i < w + k → s i = t i) → (C s ↔ C t)
  hit : ∀ s : Nat → α, ∃ i, i < w ∧ C (fun n => s (i + n))

variable {α : Type} {w k : Nat}

/-- Number of positions `j < n` whose `c`-mer `X[j, j + c)` lies in `C`. -/
noncomputable def hitCount (C : (Nat → α) → Prop) (X : Nat → α) : Nat → Nat
  | 0 => 0
  | n + 1 => hitCount C X n + (if C (fun t => X (n + t)) then 1 else 0)

/-- Number of words of `C` on the ring `X` (counted as shifts `j < c`). -/
noncomputable def HitSet.count (H : HitSet α w k) (X : Nat → α) : Nat :=
  hitCount H.C X (w + k)

theorem hitCount_zero (C : (Nat → α) → Prop) (X : Nat → α) : hitCount C X 0 = 0 := rfl

theorem hitCount_hit (C : (Nat → α) → Prop) (X : Nat → α) (n : Nat)
    (h : C (fun t => X (n + t))) : hitCount C X (n + 1) = hitCount C X n + 1 := by
  show hitCount C X n + (if C (fun t => X (n + t)) then 1 else 0) = hitCount C X n + 1
  rw [ite_pos' h]

theorem hitCount_miss (C : (Nat → α) → Prop) (X : Nat → α) (n : Nat)
    (h : ¬ C (fun t => X (n + t))) : hitCount C X (n + 1) = hitCount C X n := by
  show hitCount C X n + (if C (fun t => X (n + t)) then 1 else 0) = hitCount C X n
  rw [ite_neg' h]; rfl

theorem hitCount_period (C : (Nat → α) → Prop) {X : Nat → α} {c : Nat}
    (hX : ∀ i, X (i + c) = X i) (i : Nat) :
    hitCount C X (i + c) = hitCount C X i + hitCount C X c := by
  induction i with
  | zero => simp [hitCount_zero]
  | succ i ih =>
    have e : (fun t => X (i + c + t)) = (fun t => X (i + t)) := by
      funext t
      have : i + c + t = i + t + c := by omega
      rw [this, hX]
    have e2 : i + 1 + c = i + c + 1 := by omega
    rw [e2]
    show hitCount C X (i + c) + (if C (fun t => X (i + c + t)) then 1 else 0) =
      hitCount C X i + (if C (fun t => X (i + t)) then 1 else 0) + hitCount C X c
    rw [e, ih]
    omega

/-! ### The potential -/

/-- There is a run of `t` consecutive unhit `c`-mers ending at the window `V`
(the first `c - 1` letters of `V`). -/
def Run (H : HitSet α w k) (V : Nat → α) (t : Nat) : Prop :=
  ∃ T : Nat → α, (∀ i, i < t → ¬ H.C (fun n => T (i + n))) ∧
    (∀ i, i < w + k - 1 → T (t + i) = V i)

theorem run_zero (H : HitSet α w k) (V : Nat → α) : Run H V 0 :=
  ⟨V, fun i hi => absurd hi (Nat.not_lt_zero i), fun i _ => by rw [Nat.zero_add]⟩

theorem run_lt (H : HitSet α w k) {V : Nat → α} {t : Nat} (h : Run H V t) : t < w := by
  obtain ⟨T, hT, _⟩ := h
  obtain ⟨i, hi, hC⟩ := H.hit T
  apply Nat.lt_of_not_le
  intro hwt
  exact hT i (by omega) hC

theorem run_congr (H : HitSet α w k) {V V' : Nat → α}
    (h : ∀ i, i < w + k - 1 → V i = V' i) {t : Nat} (hr : Run H V t) : Run H V' t := by
  obtain ⟨T, hT, hV⟩ := hr
  exact ⟨T, hT, fun i hi => by rw [hV i hi, h i hi]⟩

/-- Length of the longest run of unhit `c`-mers ending at the window `V`. -/
noncomputable def phi (H : HitSet α w k) (V : Nat → α) : Nat :=
  greatest (Run H V) (w - 1)

theorem phi_le (H : HitSet α w k) (V : Nat → α) : phi H V ≤ w - 1 :=
  greatest_le _ _

theorem phi_congr (H : HitSet α w k) {V V' : Nat → α}
    (h : ∀ i, i < w + k - 1 → V i = V' i) : phi H V = phi H V' := by
  have e : Run H V = Run H V' := by
    funext t
    exact propext ⟨run_congr H h, run_congr H (fun i hi => (h i hi).symm)⟩
  show greatest (Run H V) (w - 1) = greatest (Run H V') (w - 1)
  rw [e]

/-- Across an unhit `c`-mer the potential grows by at least one. -/
theorem phi_step (H : HitSet α w k) (X : Nat → α) (j : Nat)
    (hmiss : ¬ H.C (fun n => X (j + n))) :
    phi H (fun n => X (j + n)) + 1 ≤ phi H (fun n => X (j + 1 + n)) := by
  have hr : Run H (fun n => X (j + n)) (phi H (fun n => X (j + n))) :=
    greatest_spec _ (run_zero H _) _
  generalize phi H (fun n => X (j + n)) = t at hr
  obtain ⟨T, hT, hV⟩ := hr
  have hrun : Run H (fun n => X (j + 1 + n)) (t + 1) := by
    refine ⟨fun n => if n < t + (w + k - 1) then T n else X (j + (n - t)), ?_, ?_⟩
    · intro i hi hC
      by_cases hit : i < t
      · apply hT i hit
        refine (H.loc _ _ ?_).mp hC
        intro n hn
        show (if i + n < t + (w + k - 1) then T (i + n) else X (j + (i + n - t))) = T (i + n)
        rw [ite_pos' (by omega)]
      · have hit' : i = t := by omega
        subst hit'
        apply hmiss
        refine (H.loc _ _ ?_).mp hC
        intro n hn
        show (if i + n < i + (w + k - 1) then T (i + n) else X (j + (i + n - i))) = X (j + n)
        by_cases hlt : i + n < i + (w + k - 1)
        · rw [ite_pos' hlt]
          exact hV n (by omega)
        · rw [ite_neg' hlt]
          have : i + n - i = n := by omega
          rw [this]
    · intro i hi
      show (if t + 1 + i < t + (w + k - 1) then T (t + 1 + i) else X (j + (t + 1 + i - t))) =
        X (j + 1 + i)
      by_cases hlt : t + 1 + i < t + (w + k - 1)
      · rw [ite_pos' hlt]
        have h1 := hV (1 + i) (by omega)
        have e1 : t + 1 + i = t + (1 + i) := by omega
        have e2 : j + 1 + i = j + (1 + i) := by omega
        rw [e1, e2]
        exact h1
      · rw [ite_neg' hlt]
        have : j + (t + 1 + i - t) = j + 1 + i := by omega
        rw [this]
  have hlt := run_lt H hrun
  exact le_greatest _ hrun (by omega)

/-- The "walk" of a hitting set on the sequence `X`. -/
noncomputable def HitSet.walk (H : HitSet α w k) (X : Nat → α) (j : Nat) : Nat :=
  j + (w - 1 - phi H (fun n => X (j + n)))

theorem HitSet.walk_step (H : HitSet α w k) (X : Nat → α) (j : Nat) :
    H.walk X (j + 1) + w * hitCount H.C X j ≤ H.walk X j + w * hitCount H.C X (j + 1) := by
  show j + 1 + (w - 1 - phi H (fun n => X (j + 1 + n))) + w * hitCount H.C X j ≤
    j + (w - 1 - phi H (fun n => X (j + n))) + w * hitCount H.C X (j + 1)
  have hw : 1 ≤ w := by
    obtain ⟨i, hi, _⟩ := H.hit X
    omega
  by_cases h : H.C (fun n => X (j + n))
  · rw [hitCount_hit H.C X j h, Nat.mul_add, Nat.mul_one]
    omega
  · rw [hitCount_miss H.C X j h]
    have s1 := phi_step H X j h
    have s2 := phi_le H (fun n => X (j + 1 + n))
    omega

theorem HitSet.walk_period (H : HitSet α w k) {X : Nat → α}
    (hX : ∀ i, X (i + (w + k)) = X i) (j : Nat) :
    H.walk X (j + (w + k)) = H.walk X j + (w + k) := by
  have e : (fun n => X (j + (w + k) + n)) = (fun n => X (j + n)) := by
    funext n
    have : j + (w + k) + n = j + n + (w + k) := by omega
    rw [this, hX]
  show j + (w + k) + (w - 1 - phi H (fun n => X (j + (w + k) + n))) =
    j + (w - 1 - phi H (fun n => X (j + n))) + (w + k)
  rw [e]; omega

/-- Lemma C for hitting sets: equal windows give equal relative positions of the walk. -/
theorem HitSet.walk_of_window_eq (H : HitSet α w k) {X Y : Nat → α} {i i' : Nat}
    (h : ∀ t, t < w + k - 1 → X (i + t) = Y (i' + t)) :
    H.walk X i + i' = H.walk Y i' + i := by
  have e := phi_congr H (V := fun n => X (i + n)) (V' := fun n => Y (i' + n)) h
  show i + (w - 1 - phi H (fun n => X (i + n))) + i' =
    i' + (w - 1 - phi H (fun n => Y (i' + n))) + i
  rw [e]; omega

/-! ### Abstract defect lemmas (walk `Q`, counting function `N`) -/

theorem gdefect_mono_add {w : Nat} {Q N : Nat → Nat}
    (step : ∀ j, Q (j + 1) + w * N j ≤ Q j + w * N (j + 1)) (i d : Nat) :
    Q (i + d) + w * N i ≤ Q i + w * N (i + d) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have h := step (i + d)
    show Q (i + d + 1) + w * N i ≤ Q i + w * N (i + d + 1)
    omega

theorem gdefect_mono {w : Nat} {Q N : Nat → Nat}
    (step : ∀ j, Q (j + 1) + w * N j ≤ Q j + w * N (j + 1)) {i j : Nat} (hij : i ≤ j) :
    Q j + w * N i ≤ Q i + w * N j := by
  have := gdefect_mono_add step i (j - i)
  have e : i + (j - i) = j := by omega
  rwa [e] at this

theorem gdefect_upper {w c m s : Nat} {Q N : Nat → Nat}
    (step : ∀ j, Q (j + 1) + w * N j ≤ Q j + w * N (j + 1))
    (perQ : ∀ j, Q (j + c) = Q j + c) (perN : ∀ j, N (j + c) = N j + N c)
    (cnt : N c ≤ m) (hc : c + s = m * w) {i j : Nat} (hj : j ≤ i + c) :
    Q i + w * N j ≤ Q j + w * N i + s := by
  have h1 := gdefect_mono step hj
  have h4 : w * N c ≤ w * m := Nat.mul_le_mul_left w cnt
  have h5 : w * m = m * w := Nat.mul_comm w m
  rw [perN i, Nat.mul_add, perQ i] at h1
  omega

/-! ### The ladder for hitting sets -/

section ChainH
variable (H : HitSet α w k) (q : Nat) (z o : α)

local notation "Q[" b "]" => HitSet.walk H (ladderRing w k q b z o)
local notation "N[" b "]" => hitCount (HitSet.C H) (ladderRing w k q b z o)

theorem hring_mono (b : Nat) {i j : Nat} (hij : i ≤ j) :
    Q[b] j + w * N[b] i ≤ Q[b] i + w * N[b] j :=
  gdefect_mono (H.walk_step _) hij

theorem hring_upper {m s : Nat} (hc : w + k + s = m * w) (b : Nat)
    (hopt : H.count (ladderRing w k q b z o) ≤ m) {i j : Nat} (hj : j ≤ i + (w + k)) :
    Q[b] i + w * N[b] j ≤ Q[b] j + w * N[b] i + s :=
  gdefect_upper (H.walk_step _) (H.walk_period (ladderRing_period w k q b z o))
    (hitCount_period H.C (ladderRing_period w k q b z o)) hopt hc hj

theorem hladder_shared (b : Nat) (hb : q * b + q + 1 ≤ w + k) :
    Q[b + 1] (w + k - q * b) = Q[b] (w + k - q * b) ∧ Q[b + 1] 0 + q = Q[b] q := by
  have h1 := H.walk_of_window_eq (ladder_window1 w k q b z o hb)
  have h2 := H.walk_of_window_eq (ladder_window2 w k q b z o hb)
  omega

theorem hladder_transfer {m s : Nat} (hq : 1 ≤ q) (hqs : q + s < w)
    (hc : w + k + s = m * w) (R : Nat) (hb : q * R + q + 1 ≤ w + k)
    (h1 : H.count (ladderRing w k q (R + 1) z o) ≤ m) (e : Nat)
    (inv : Q[R] q + w * N[R] (w + k - q * R) + e ≤
      Q[R] (w + k - q * R) + w * N[R] q + s) :
    Q[R + 1] 0 + w * N[R + 1] (w + k - q * R) + e + q ≤ Q[R + 1] (w + k - q * R) + s := by
  obtain ⟨e1, e2⟩ := hladder_shared H q z o R hb
  have m1 := hring_mono H q z o R (i := q) (j := w + k - q * R) (by omega)
  have m2 := hring_mono H q z o (R + 1) (i := 0) (j := w + k - q * R) (by omega)
  have u2 := hring_upper H q z o hc (R + 1) h1 (i := 0) (j := w + k - q * R) (by omega)
  rw [hitCount_zero, Nat.mul_zero] at m2 u2
  have c1 : N[R + 1] (w + k - q * R) + N[R] q ≤ N[R] (w + k - q * R) := by
    apply le_of_mul_lt_mul_add (w := w)
    rw [Nat.mul_add]
    omega
  have c2 : N[R] (w + k - q * R) ≤ N[R + 1] (w + k - q * R) + N[R] q := by
    apply le_of_mul_lt_mul_add (w := w)
    rw [Nat.mul_add]
    omega
  have c3 : N[R] (w + k - q * R) = N[R + 1] (w + k - q * R) + N[R] q := by omega
  have c4 : w * N[R] (w + k - q * R) =
      w * N[R + 1] (w + k - q * R) + w * N[R] q := by
    rw [c3, Nat.mul_add]
  omega

theorem hladder_chain {m s : Nat} (hq : 1 ≤ q) (hqs : q + s < w)
    (hc : w + k + s = m * w) (b M : Nat)
    (hopt : ∀ j, j ≤ M + 1 → H.count (ladderRing w k q (b + j) z o) ≤ m)
    (hb : q * (b + M) + q + 1 ≤ w + k) :
    Q[b + M + 1] 0 + w * N[b + M + 1] (w + k - q * (b + M)) + q * (M + 1) ≤
      Q[b + M + 1] (w + k - q * (b + M)) + s := by
  induction M with
  | zero =>
    simp only [Nat.add_zero, Nat.zero_add] at hb ⊢
    have u := hring_upper H q z o hc b (hopt 0 (by omega)) (i := q) (j := w + k - q * b)
      (by omega)
    have t := hladder_transfer H q z o hq hqs hc b hb (hopt 1 (by omega)) 0 (by omega)
    have : q * 1 = q := Nat.mul_one q
    omega
  | succ M ih =>
    have ms : q * (b + M + 1) = q * (b + M) + q := Nat.mul_succ q (b + M)
    have ms' : q * (M + 1 + 1) = q * (M + 1) + q := Nat.mul_succ q (M + 1)
    have hb' : q * (b + M + 1) + q + 1 ≤ w + k := hb
    have g := ih (fun j hj => hopt j (by omega)) (by omega)
    have a1 := hring_mono H q z o (b + M + 1) (i := 0) (j := q) (by omega)
    have a2 := hring_mono H q z o (b + M + 1) (i := w + k - q * (b + M + 1))
      (j := w + k - q * (b + M)) (by omega)
    rw [hitCount_zero, Nat.mul_zero] at a1
    have t := hladder_transfer H q z o hq hqs hc (b + M + 1) hb'
      (hopt (M + 2) (by omega)) (q * (M + 1)) (by omega)
    show Q[b + M + 1 + 1] 0 + w * N[b + M + 1 + 1] (w + k - q * (b + M + 1)) +
        q * (M + 1 + 1) ≤ Q[b + M + 1 + 1] (w + k - q * (b + M + 1)) + s
    omega

end ChainH

/-- **Theorem L (ladder for universal hitting sets).**  Let `c = w + k`, `c + s = m w` with
`1 ≤ q` and `q + s < w` (so `m = ⌈c/w⌉`, `s` is the slack and `q < r = w - s`; such `q`
exists iff `k ≢ 1 (mod w)`).  With `n = ⌊s/q⌋ + 2` and `b + n - 1 ≤ ⌊(c - 1)/q⌋`, no set of
words of length `c` that meets every `w` consecutive `c`-mers has at most `m` words on each
of the `n` consecutive ladder rings `X_b, …, X_{b+n-1}`. -/
theorem ladderHit (H : HitSet α w k) (q b m s : Nat) (z o : α)
    (hq : 1 ≤ q) (hqs : q + s < w) (hc : w + k + s = m * w)
    (hB : b + (s / q + 2) - 1 ≤ (w + k - 1) / q) :
    ¬ ∀ j, j < s / q + 2 → H.count (ladderRing w k q (b + j) z o) ≤ m := by
  intro hopt
  have hmul : (b + (s / q + 2) - 1) * q ≤ w + k - 1 :=
    (Nat.le_div_iff_mul_le hq).mp hB
  have hlt : s < q * (s / q + 1) := Nat.lt_mul_div_succ s hq
  generalize s / q = M at hmul hlt hopt
  have e : b + (M + 2) - 1 = b + M + 1 := by omega
  rw [e, Nat.mul_comm, Nat.mul_succ] at hmul
  have hc' := hladder_chain H q z o hq hqs hc b M
    (fun j hj => hopt j (by omega)) (by omega)
  have mo := hring_mono H q z o (b + M + 1) (i := 0) (j := w + k - q * (b + M)) (by omega)
  rw [hitCount_zero, Nat.mul_zero] at mo
  omega

/-- Theorem I: for `k = 2`, any two letters and any `w ≥ 2`, no
hitting set has at most two words on each of `w` consecutive rings `z^(c-b) o^b`. -/
theorem ladderHit_k2 {w : Nat} (H : HitSet α w 2) (b : Nat) (z o : α) (hw : 2 ≤ w)
    (hB : b + w ≤ w + 2) :
    ¬ ∀ j, j < w → H.count (ladderRing w 2 1 (b + j) z o) ≤ 2 := by
  have h := ladderHit H 1 b 2 (w - 2) z o (Nat.le_refl 1) (by omega) (by omega)
    (by rw [Nat.div_one, Nat.div_one]; omega)
  rw [Nat.div_one] at h
  have e : w - 2 + 2 = w := by omega
  rw [e] at h
  exact h

/-! ### Schemes as hitting sets -/

/-- The charged contexts of a scheme form a hitting set.  Only the bound `f < w` is used,
not forwardness. -/
def Scheme.chargedSet (S : Scheme α w k) : HitSet α w k where
  C := fun s => S.f (fun n => s (n + 1)) + 1 ≠ S.f s
  loc := by
    intro s t h
    have e1 : S.f s = S.f t := S.loc s t (fun i hi => h i (by omega))
    have e2 : S.f (fun n => s (n + 1)) = S.f (fun n => t (n + 1)) :=
      S.loc _ _ (fun i hi => h (i + 1) (by omega))
    rw [e1, e2]
  hit := by
    intro s
    apply Classical.byContradiction
    intro hno
    have hall : ∀ i, i < w →
        S.f (fun n => s (i + 1 + n)) + 1 = S.f (fun n => s (i + n)) := by
      intro i hi
      apply Classical.byContradiction
      intro hne
      apply hno
      refine ⟨i, hi, ?_⟩
      show S.f (fun n => s (i + (n + 1))) + 1 ≠ S.f (fun n => s (i + n))
      have e : (fun n => s (i + (n + 1))) = (fun n => s (i + 1 + n)) := by
        funext n
        have : i + (n + 1) = i + 1 + n := by omega
        rw [this]
      rw [e]
      exact hne
    have hsum : ∀ i, i ≤ w → S.f (fun n => s (i + n)) + i = S.f (fun n => s (0 + n)) := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        have a := hall i (by omega)
        have b := ih (by omega)
        omega
    have h1 := hsum w (Nat.le_refl w)
    have h2 := S.bound (fun n => s (0 + n))
    omega

theorem Scheme.charges_eq_count (S : Scheme α w k) (X : Nat → α) :
    S.charges X = S.chargedSet.count X := by
  have key : ∀ n, jumpCount (S.pos X) n = hitCount S.chargedSet.C X n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have e : (fun m => X (n + (m + 1))) = (fun i => X (n + 1 + i)) := by
        funext m
        have : n + (m + 1) = n + 1 + m := by omega
        rw [this]
      have iff : S.pos X (n + 1) ≠ S.pos X n ↔ S.chargedSet.C (fun t => X (n + t)) := by
        show n + 1 + S.f (fun i => X (n + 1 + i)) ≠ n + S.f (fun i => X (n + i)) ↔
          S.f (fun m => X (n + (m + 1))) + 1 ≠ S.f (fun t => X (n + t))
        rw [e]
        constructor <;> intro h <;> omega
      by_cases hC : S.chargedSet.C (fun t => X (n + t))
      · rw [hitCount_hit _ X n hC, jumpCount_jump (S.pos X) (iff.mpr hC), ih]
      · rw [hitCount_miss _ X n hC, ← ih]
        have hj : S.pos X (n + 1) = S.pos X n := by
          apply Classical.byContradiction
          intro hne
          exact hC (iff.mp hne)
        simp [jumpCount, hj]
  exact key (w + k)

/-- Theorem 1′ for schemes (`ladderM`) as a corollary of the hitting-set theorem. -/
theorem ladderM_of_hitSet (S : Scheme α w k) (q b m s : Nat) (z o : α)
    (hq : 1 ≤ q) (hqs : q + s < w) (hc : w + k + s = m * w)
    (hB : b + (s / q + 2) - 1 ≤ (w + k - 1) / q) :
    ¬ ∀ j, j < s / q + 2 → S.charges (ladderRing w k q (b + j) z o) ≤ m := by
  intro hopt
  apply ladderHit S.chargedSet q b m s z o hq hqs hc hB
  intro j hj
  rw [← S.charges_eq_count]
  exact hopt j hj

end Minimizers
