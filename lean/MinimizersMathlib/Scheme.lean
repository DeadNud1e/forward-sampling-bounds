/-
Corollary for forward schemes: the charged words of any forward `(w, k)`-scheme form a hitting
set, hence obey Theorems A and B.
-/
import MinimizersMathlib.Main

open Finset Classical
open Minimizers (HitSet Scheme)

set_option linter.unusedSectionVars false

namespace MinimizersMathlib

variable {α : Type} [Fintype α] {w k : ℕ}

/-- The words (of length `w + k`) of a `Minimizers.HitSet`. -/
noncomputable def hitWords (H : HitSet α w k) (hc : 0 < w + k) : Finset (Fin (w + k) → α) :=
  univ.filter (fun x => H.C (ext hc x))

theorem hitWords_isHitting (H : HitSet α w k) (hc : 0 < w + k) :
    IsHitting w k (hitWords H hc) := by
  intro X
  obtain ⟨j, hj, hm⟩ := H.hit X
  refine ⟨j, hj, ?_⟩
  simp only [hitWords, mem_filter, mem_univ, true_and]
  refine (H.loc _ _ ?_).2 hm
  intro i hi
  show win (w + k) X j ⟨i % (w + k), _⟩ = X (j + i)
  show X (j + i % (w + k)) = X (j + i)
  rw [Nat.mod_eq_of_lt hi]

/-- The charged words of a forward scheme: words `x` of length `w + k` whose two windows
`x[0, c-1)` and `x[1, c)` get sampled positions that do not differ by the shift. -/
noncomputable def chargedWords (S : Scheme α w k) (hc : 0 < w + k) : Finset (Fin (w + k) → α) :=
  hitWords S.chargedSet hc

theorem chargedWords_isHitting (S : Scheme α w k) (hc : 0 < w + k) :
    IsHitting w k (chargedWords S hc) :=
  hitWords_isHitting S.chargedSet hc

/-- A word is charged iff the sampled positions of its two windows are not related by the
shift (`f` is evaluated on any sequence starting with the word). -/
theorem mem_chargedWords (S : Scheme α w k) (hc : 0 < w + k) (x : Fin (w + k) → α) :
    x ∈ chargedWords S hc ↔
      S.f (fun n => ext hc x (n + 1)) + 1 ≠ S.f (ext hc x) := by
  unfold chargedWords hitWords
  rw [mem_filter]
  simp only [mem_univ, true_and]
  rfl

/-- **Forward schemes.** For `w ≥ 2`, `k ≥ 1`, `k ≢ 1 (mod w)`, every forward `(w, k)`-scheme
has at least `ringBound + σ(σ-1)/2 · ⌊(c-1)/(s+2)⌋` charged words. -/
theorem scheme_charged_ge (hw : 2 ≤ w) (hk : k % w ≠ 1) (S : Scheme α w k) :
    ringBound α w (w + k) +
      Fintype.card α * (Fintype.card α - 1) / 2 *
        ((w + k - 1) / ((w + k + w - 1) / w * w - (w + k) + 2)) ≤
      (chargedWords S (by omega)).card :=
  hitting_card_ge hw hk (chargedWords_isHitting S (by omega))

/-- **Forward schemes: the ring bound is not attained** when `k ≢ 1 (mod w)`. -/
theorem scheme_ringBound_lt (hw : 2 ≤ w) (hk1 : 1 ≤ k) (hk : k % w ≠ 1)
    (hσ : 2 ≤ Fintype.card α) (S : Scheme α w k) :
    ringBound α w (w + k) < (chargedWords S (by omega)).card :=
  ringBound_lt_card hw hk1 hk hσ (chargedWords_isHitting S (by omega))

end MinimizersMathlib
