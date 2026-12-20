# TODO

Longer notes on parked ideas are in [TODO-details.md](TODO-details.md).

- [ ] `Fib/Stack.lean`: add a checked variant of `fibStack` returning `Option Nat`
      (`none` when the fuel guard trips), and prove `fibStackOpt n fuel = some v → v = fib n`,
      so a partial sum can never be returned silently. This will touch `drive` and its
      lemmas: a good moment to apply the parked `drive_ind` refactoring, see
      [TODO-details.md](TODO-details.md#refactoring-proposal-an-induction-principle-for-drive-fibstacklean).
- [x] (done: table version, `fibMemo_eq_fib`; the eviction story linking it to `Acc` is
      still only in the module docstring) New `Fib/Memo.lean`: the memoized step between `Spec` and `Acc` (cache, then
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
