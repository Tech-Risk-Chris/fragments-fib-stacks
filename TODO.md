# TODO

- [ ] `Fib/Stack.lean`: add a checked variant of `fibStack` returning `Option Nat`
      (`none` when the fuel guard trips), and prove `fibStackOpt n fuel = some v → v = fib n`,
      so a partial sum can never be returned silently.
- [ ] New `Fib/Memo.lean`: the memoized step between `Spec` and `Acc` (cache, then
      eviction analysis leading to the window of size 2). Start with the simple version:
      a table of size `n + 1` (array/vector indexed by `k`) rather than a hash map.
      Prove `fibMemo n = fib n`; the invariant is "every filled entry `k` holds `fib k`".
      Then `Acc` can be presented as the same table with everything older than the last
      two entries evicted.
- [ ] `Fib/Memo.lean` (follow-up): hash-map variant of the cache. It is the natural
      choice for a cache, and reasoning about the keys is easy here: `Nat` keys have
      plain decidable equality, unlike e.g. case-insensitive strings, where key equality
      is a custom relation. Same invariant as the table version: every stored entry
      `k ↦ v` has `v = fib k`.
