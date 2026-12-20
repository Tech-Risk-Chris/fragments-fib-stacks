import Stacks.Fib.Spec

/-!
# Fibonacci, memoization: a cache indexed by `k`

The spec's tree recursion, but every call goes through a cache: a table with one slot per
index `0..n`, allocated once by `fibMemo` and threaded through the recursion in `StateM`.
A slot is `none` until `fib k` has been computed, so each `fib k` is computed at most once
and the exponential tree collapses to `n + 1` distinct calls.

* `cached` is the memoization combinator: look the slot up, or run the computation and
  store its result. It is the only code that touches the table.
* `go` is the spec's recursion with each case wrapped in `cached`.

Proof strategy: one invariant, `Sound t` ("every filled slot `k` holds `fib k`").
`cached_returns` shows once that `cached` preserves it; `go_returns` then follows the
shape of `fib` itself.

Notes:
* Soundness does not depend on the table size: a store out of bounds is simply dropped.
  The size `n + 1` only matters for *speed* (every result gets cached), which the theorems
  do not cover; `Tests.lean` checks it indirectly with a call the naive spec could never finish.
* The call stack is still `n` frames deep: memoization fixes the repeated work, not the
  stack. The accumulator (`Stacks.Fib.Acc`) is the version that drops the stack as well.
-/

namespace Fib.Memo

open Fib

/-- The cache: slot `k` is `none` until `fib k` has been computed. -/
abbrev Table := Array (Option Nat)

abbrev M := StateM Table

/-- Memoization combinator: return the cached value for `k`, or run `compute` and store it. -/
def cached (k : Nat) (compute : M Nat) : M Nat := do
  match (← get)[k]? with
  | some (some v) => pure v
  | _ =>
    let v ← compute
    modify (·.setIfInBounds k (some v))
    pure v

/-- Tree recursion, as in the spec, but every call goes through the cache. -/
def go : Nat → M Nat
  | 0     => cached 0 (pure 0)
  | 1     => cached 1 (pure 1)
  | k + 2 => cached (k + 2) (do
      let a ← go k
      let b ← go (k + 1)
      pure (a + b))

/-- Allocate a table with one slot per index `0..n`, then run. -/
def fibMemo (n : Nat) : Nat :=
  ((go n).run (Array.replicate (n + 1) none)).run.1

/-! ### Correctness -/

/-- The invariant: every filled slot holds the right value. -/
def Sound (t : Table) : Prop := ∀ k v, t[k]? = some (some v) → v = fib k

/-- `m` returns `fib k` and keeps the table sound. -/
def Returns (k : Nat) (m : M Nat) : Prop :=
  ∀ t, Sound t → (m.run t).run.1 = fib k ∧ Sound (m.run t).run.2

theorem sound_empty (n : Nat) : Sound (Array.replicate n none) := by
  intro k v h
  simp [Array.getElem?_replicate] at h

/-- Storing the *right* value in a slot keeps the table sound. -/
theorem sound_set {t : Table} (hs : Sound t) (k : Nat) :
    Sound (t.setIfInBounds k (some (fib k))) := by
  intro j v h
  rw [Array.getElem?_setIfInBounds] at h
  split at h
  · rename_i hk
    subst hk
    split at h <;> simp_all
  · exact hs j v h

/-- `cached` is correct for any computation that is. This is the only lemma about the table. -/
theorem cached_returns {k : Nat} {compute : M Nat} (hc : Returns k compute) :
    Returns k (cached k compute) := by
  intro t hs
  cases hk : t[k]? with
  | none =>
    obtain ⟨h1, h2⟩ := hc t hs
    simp [cached, hk]
    rw [h1]; exact ⟨rfl, sound_set h2 k⟩
  | some o =>
    cases o with
    | none =>
      obtain ⟨h1, h2⟩ := hc t hs
      simp [cached, hk]
      rw [h1]; exact ⟨rfl, sound_set h2 k⟩
    | some v =>
      simp [cached, hk]
      exact ⟨hs k v hk, hs⟩

/-- Follows the shape of `fib`: two base cases, and `k + 2` uses `go k` then `go (k + 1)`. -/
theorem go_returns : ∀ k, Returns k (go k)
  | 0 => cached_returns (fun _ hs => ⟨rfl, hs⟩)
  | 1 => cached_returns (fun _ hs => ⟨rfl, hs⟩)
  | k + 2 => cached_returns (fun t hs => by
      obtain ⟨ha, hsa⟩ := go_returns k t hs
      obtain ⟨hb, hsb⟩ := go_returns (k + 1) _ hsa
      simp [StateT.run_bind]
      exact ⟨by rw [ha, hb]; rfl, hsb⟩)

theorem fibMemo_eq_fib (n : Nat) : fibMemo n = fib n :=
  (go_returns n _ (sound_empty _)).1

end Fib.Memo
