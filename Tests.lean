import Stacks

/-!
# Tests

The equivalence theorems (`fibAcc_eq_fib`, `fibStack_eq_fib`) already cover every `n`, so
these checks do the jobs a proof cannot:

* anchor the *spec* `fib` to known values (the spec is trusted by reading; this checks
  that we wrote the right recurrence);
* run the *compiled* code at sizes where kernel evaluation would be hopeless;
* document the one caveat: `fibStack` with too little fuel returns a partial sum.

Every check here fails the build when it is false (unlike a plain `#eval`).
`lake test` builds this library.
-/

open Fib Fib.Memo Fib.Acc Fib.Stack

/-! ## Anchoring the spec (kernel-checked) -/

example : (List.range 13).map fib = [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144] := by
  decide

example : fib 20 = 6765 := by decide

/-! ## Known larger values, against the compiled code -/

#guard fib 25 == 75025
#guard fibAcc 50  == 12586269025
#guard fibAcc 90  == 2880067194370816120   -- last value that fits in 63 bits
#guard fibAcc 100 == 354224848179261915075 -- exercises bignum arithmetic
#guard fibStack 20 (2 ^ 20) == 6765
-- naive `fib 90` would need ~2^90 calls; finishing at all shows the cache is working
#guard fibMemo 90 == 2880067194370816120
#guard fibMemo 1000 == fibAcc 1000

/-! ## All three strategies agree (spot-checks of what the theorems prove for all `n`) -/

#guard (List.range 21).all fun n => fibMemo n == fib n
#guard (List.range 21).all fun n => fibAcc n == fib n
#guard (List.range 21).all fun n => fibStack n (2 ^ n) == fib n

/-! ## Stack safety: the accumulator at a size where deep recursion would overflow -/

-- `fib 100000` has 20899 digits; the check also shows the loop finishes without a crash.
#guard (toString (fibAcc 100000)).length == 20899

/-! ## Caveat: too little fuel gives a partial sum, not an error -/

#guard fibStack 10 1 != fib 10
#guard fibStack 10 0 == 0
