/-!
# Fibonacci, strategy 1: the spec (the call stack owns the pending work)

Plain tree recursion. Pending work lives on the *call stack*: `n` frames deep and
about `2ⁿ` calls in total. This is the definition the other two strategies
(`Stacks.Fib.Acc`, `Stacks.Fib.Stack`) are proved equal to, so it is also the only
thing they share.
-/

namespace Fib

def fib : Nat → Nat
  | 0     => 0
  | 1     => 1
  | n + 2 => fib n + fib (n + 1)

@[simp] theorem fib_zero : fib 0 = 0 := rfl
@[simp] theorem fib_one  : fib 1 = 1 := rfl
theorem fib_add_two (n : Nat) : fib (n + 2) = fib n + fib (n + 1) := rfl

end Fib
