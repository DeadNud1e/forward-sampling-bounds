/-
Theorem 1′: ladders for arbitrary `k` (rings with at most `m` charges).
-/
import Minimizers.CoreM
import Minimizers.Ladder

namespace Minimizers

variable {α : Type} {w k : Nat}

section ChainM
variable (S : Scheme α w k) (q : Nat) (z o : α)

local notation "P[" b "]" => Scheme.pos S (ladderRing w k q b z o)
local notation "J[" b "]" => jumpCount (Scheme.pos S (ladderRing w k q b z o))

theorem ring_mono (b : Nat) {i j : Nat} (hij : i ≤ j) :
    P[b] j + w * J[b] i ≤ P[b] i + w * J[b] j :=
  defect_mono (S.pos_succ _) (fun _ => Nat.le_add_right _ _)
    (fun j => Nat.add_lt_add_left (S.bound _) j) hij

theorem ring_upper {m s : Nat} (hc : w + k + s = m * w) (b : Nat)
    (hopt : S.charges (ladderRing w k q b z o) ≤ m) {i j : Nat}
    (hij : i ≤ j) (hj : j ≤ i + (w + k)) :
    P[b] i + w * J[b] j ≤ P[b] j + w * J[b] i + s :=
  defect_upper (S.pos_succ _) (fun _ => Nat.le_add_right _ _)
    (fun j => Nat.add_lt_add_left (S.bound _) j)
    (S.pos_period (ladderRing_period w k q b z o)) hopt hc hij hj

/-- Transfer from `X_R` to `X_{R+1}` through the two shared windows: the band index is
preserved and the defect drops by `q`. -/
theorem ladderM_transfer {m s : Nat} (hq : 1 ≤ q) (hqs : q + s < w)
    (hc : w + k + s = m * w) (R : Nat) (hb : q * R + q + 1 ≤ w + k)
    (h1 : S.charges (ladderRing w k q (R + 1) z o) ≤ m) (e : Nat)
    (inv : P[R] q + w * J[R] (w + k - q * R) + e ≤
      P[R] (w + k - q * R) + w * J[R] q + s) :
    P[R + 1] 0 + w * J[R + 1] (w + k - q * R) + e + q ≤ P[R + 1] (w + k - q * R) + s := by
  obtain ⟨e1, e2⟩ := ladder_shared S q z o R hb
  have m1 := ring_mono S q z o R (i := q) (j := w + k - q * R) (by omega)
  have m2 := ring_mono S q z o (R + 1) (i := 0) (j := w + k - q * R) (by omega)
  have u2 := ring_upper S q z o hc (R + 1) h1 (i := 0) (j := w + k - q * R)
    (by omega) (by omega)
  rw [jumpCount_zero, Nat.mul_zero] at m2 u2
  have c1 : J[R + 1] (w + k - q * R) + J[R] q ≤ J[R] (w + k - q * R) := by
    apply le_of_mul_lt_mul_add (w := w)
    rw [Nat.mul_add]
    omega
  have c2 : J[R] (w + k - q * R) ≤ J[R + 1] (w + k - q * R) + J[R] q := by
    apply le_of_mul_lt_mul_add (w := w)
    rw [Nat.mul_add]
    omega
  have c3 : J[R] (w + k - q * R) = J[R + 1] (w + k - q * R) + J[R] q := by omega
  have c4 : w * J[R] (w + k - q * R) =
      w * J[R + 1] (w + k - q * R) + w * J[R] q := by
    rw [c3, Nat.mul_add]
  omega

/-- Along a run of optimal rings `X_b, …, X_{b+M+1}` the defect of `γ_{b+M+1}` is at most
`s - (M+1) q`. -/
theorem ladderM_chain {m s : Nat} (hq : 1 ≤ q) (hqs : q + s < w)
    (hc : w + k + s = m * w) (b M : Nat)
    (hopt : ∀ j, j ≤ M + 1 → S.charges (ladderRing w k q (b + j) z o) ≤ m)
    (hb : q * (b + M) + q + 1 ≤ w + k) :
    P[b + M + 1] 0 + w * J[b + M + 1] (w + k - q * (b + M)) + q * (M + 1) ≤
      P[b + M + 1] (w + k - q * (b + M)) + s := by
  induction M with
  | zero =>
    simp only [Nat.add_zero, Nat.zero_add] at hb ⊢
    have u := ring_upper S q z o hc b (hopt 0 (by omega)) (i := q) (j := w + k - q * b)
      (by omega) (by omega)
    have t := ladderM_transfer S q z o hq hqs hc b hb (hopt 1 (by omega)) 0 (by omega)
    have : q * 1 = q := Nat.mul_one q
    omega
  | succ M ih =>
    have ms : q * (b + M + 1) = q * (b + M) + q := Nat.mul_succ q (b + M)
    have ms' : q * (M + 1 + 1) = q * (M + 1) + q := Nat.mul_succ q (M + 1)
    have hb' : q * (b + M + 1) + q + 1 ≤ w + k := hb
    have g := ih (fun j hj => hopt j (by omega)) (by omega)
    have a1 := ring_mono S q z o (b + M + 1) (i := 0) (j := q) (by omega)
    have a2 := ring_mono S q z o (b + M + 1) (i := w + k - q * (b + M + 1))
      (j := w + k - q * (b + M)) (by omega)
    rw [jumpCount_zero, Nat.mul_zero] at a1
    have t := ladderM_transfer S q z o hq hqs hc (b + M + 1) hb'
      (hopt (M + 2) (by omega)) (q * (M + 1)) (by omega)
    show P[b + M + 1 + 1] 0 + w * J[b + M + 1 + 1] (w + k - q * (b + M + 1)) +
        q * (M + 1 + 1) ≤ P[b + M + 1 + 1] (w + k - q * (b + M + 1)) + s
    omega

end ChainM

/-- **Theorem 1′ (ladder with step `q`, any `k`).**  Let `c = w + k`, `c + s = m w` with
`q + s < w` and `1 ≤ q` (so `m = ⌈c/w⌉`, `s` is the slack, and `q < r = w - s`).
With `n = ⌊s/q⌋ + 2` and `b + n - 1 ≤ ⌊(c - 1)/q⌋`, no forward scheme has at most `m`
charges on each of the `n` consecutive ladder rings `X_b, …, X_{b+n-1}`. -/
theorem ladderM (S : Scheme α w k) (q b m s : Nat) (z o : α)
    (hq : 1 ≤ q) (hqs : q + s < w) (hc : w + k + s = m * w)
    (hB : b + (s / q + 2) - 1 ≤ (w + k - 1) / q) :
    ¬ ∀ j, j < s / q + 2 → S.charges (ladderRing w k q (b + j) z o) ≤ m := by
  intro hopt
  have hmul : (b + (s / q + 2) - 1) * q ≤ w + k - 1 :=
    (Nat.le_div_iff_mul_le hq).mp hB
  have hlt : s < q * (s / q + 1) := Nat.lt_mul_div_succ s hq
  generalize s / q = M at hmul hlt hopt
  have e : b + (M + 2) - 1 = b + M + 1 := by omega
  rw [e, Nat.mul_comm, Nat.mul_succ] at hmul
  have hc' := ladderM_chain S q z o hq hqs hc b M
    (fun j hj => hopt j (by omega)) (by omega)
  have mo := ring_mono S q z o (b + M + 1) (i := 0) (j := w + k - q * (b + M)) (by omega)
  rw [jumpCount_zero, Nat.mul_zero] at mo
  omega

/-- The parameters of `ladderM` force `q < k` (for `k ≥ 1`). -/
theorem ladderM_q_lt_k {w k q m s : Nat} (hk : 1 ≤ k) (hqs : q + s < w)
    (hc : w + k + s = m * w) : q < k := by
  match m, hc with
  | 0, hc => omega
  | 1, hc => omega
  | m + 2, hc =>
    have : (m + 2) * w = m * w + 2 * w := Nat.add_mul m 2 w
    omega

/-- The theorem is not vacuous: the ladder has at least `n` rings (`b = 1` is allowed). -/
theorem ladderM_nonempty (w k q m s : Nat) (hk : 1 ≤ k) (hq : 1 ≤ q) (hqs : q + s < w)
    (hc : w + k + s = m * w) : s / q + 2 ≤ (w + k - 1) / q := by
  have hqk := ladderM_q_lt_k hk hqs hc
  have h : (s + q * 2) / q ≤ (w + k - 1) / q := Nat.div_le_div_right (by omega)
  rw [Nat.add_mul_div_left _ _ hq] at h
  exact h

/-- `ladderM` with `m = ⌈(w+k)/w⌉` and the slack `s = m w - (w+k)` written out. -/
theorem ladderM_ceil (S : Scheme α w k) (q b : Nat) (z o : α)
    (hq : 1 ≤ q)
    (hqs : q + ((w + k + w - 1) / w * w - (w + k)) < w)
    (hB : b + (((w + k + w - 1) / w * w - (w + k)) / q + 2) - 1 ≤ (w + k - 1) / q) :
    ¬ ∀ j, j < ((w + k + w - 1) / w * w - (w + k)) / q + 2 →
      S.charges (ladderRing w k q (b + j) z o) ≤ (w + k + w - 1) / w := by
  have hw : 0 < w := by omega
  have d := Nat.div_add_mod (w + k + w - 1) w
  have md := Nat.mod_lt (w + k + w - 1) hw
  have cm : (w + k + w - 1) / w * w = w * ((w + k + w - 1) / w) := Nat.mul_comm _ _
  exact ladderM S q b _ _ z o hq hqs (by omega) hB

/-- The old Theorem 1 (`k ≤ w`, two charges) is the case `m = 2`, `s = w - k`. -/
theorem ladder_of_ladderM (S : Scheme α w k) (q b : Nat) (z o : α)
    (hkw : k ≤ w) (hq : 1 ≤ q) (hqk : q < k)
    (hB : b + ((w - k) / q + 2) - 1 ≤ (w + k - 1) / q) :
    ¬ ∀ m, m < (w - k) / q + 2 → S.charges (ladderRing w k q (b + m) z o) ≤ 2 :=
  ladderM S q b 2 (w - k) z o hq (by omega) (by omega) hB

end Minimizers
