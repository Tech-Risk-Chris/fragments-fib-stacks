import Stacks.Fib.Spec

/-!
# Fibonacci, strategy 2: `StateM` accumulator (no stack builds up)

A different algorithm from the spec. The state is the sliding window
`(fib k, fib (k+1))`, and `loop` calls itself only as its last step, so nothing is
left pending and it compiles to a jump.

The proof is plain induction, but only after generalizing: `loop_window` states the
result for any starting window `k`, not just `0`. Without that, the inductive
hypothesis doesn't fit the goal. Each unrolling is `rfl`, so no monad lemmas are needed.
-/

namespace Fib.Acc

open Fib

/-- The pure transition, written once: `(a, b) ↦ (b, a + b)`. -/
def window : Nat × Nat → Nat × Nat
  | (a, b) => (b, a + b)

/-- The window `(fib k, fib (k+1))` moves to `(fib (k+1), fib (k+2))`:
    this is the Fibonacci recurrence itself. -/
theorem window_fib (k : Nat) : window (fib k, fib (k + 1)) = (fib (k + 1), fib (k + 2)) := rfl

/-- Monadic shell around `window`. -/
def slide : StateM (Nat × Nat) Unit :=
  modify window

/-- `loop n` is in tail position after `slide`, so it compiles to a jump. -/
def loop : Nat → StateM (Nat × Nat) Unit
  | 0     => pure ()
  | n + 1 => do slide; loop n

def fibAcc (n : Nat) : Nat :=
  ((loop n).run (0, 1)).run.2.1

/-- One unrolling is definitional: no monad lemmas are needed. -/
theorem run_loop_succ (n : Nat) (w : Nat × Nat) :
    (loop (n + 1)).run w = (loop n).run (window w) := rfl

/-- The generalized invariant: started on window `k`, `n` slides reach window `k + n`.
    Generalizing over `k` is what makes the induction go through. -/
theorem loop_window (n k : Nat) :
    (loop n).run (fib k, fib (k + 1)) = pure ((), (fib (k + n), fib (k + n + 1))) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have h := ih (k + 1)
    rw [show k + 1 + n = k + (n + 1) by omega] at h
    rw [run_loop_succ, window_fib]
    exact h

theorem fibAcc_eq_fib (n : Nat) : fibAcc n = fib n := by
  have h := loop_window n 0
  simp only [Nat.zero_add] at h
  unfold fibAcc
  show ((loop n).run (fib 0, fib 1)).run.2.1 = fib n
  rw [h]
  rfl

-- #eval fibAcc 90              -- 2880067194370816120 (checked in Tests.lean)

end Fib.Acc
