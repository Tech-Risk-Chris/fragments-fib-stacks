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
- [ ] New `Fib/Doubling.lean`: fast doubling, `fib n` in about `log n` steps and `log n`
      recursion depth, with no cache at all. From the pair `(a, b) = (fib k, fib (k+1))`:
      `fib (2k) = a * (2b - a)` and `fib (2k+1) = a² + b²`, then recurse on `n / 2`.
      Expected difficulty: the structure is routine (strong induction on `n`, splitting
      `n = 2 * (n / 2) + n % 2`, a pair-returning recursive function), but the algebra is not.
      The two doubling identities are nonlinear (`omega` rejects products of variables, and
      `ring` needs Mathlib), but core Lean's `grind` closes such goals without Mathlib
      (checked on v4.37.1 for `(a + b) * (a + b) = a * a + 2 * (a * b) + b * b` and for the
      addition formula `fib (m + n + 1) = fib (m + 1) * fib (n + 1) + fib m * fib n`,
      proved by induction on `n`). Plan: prove the addition formula, then derive both
      doubling identities. Truncated `Nat` subtraction in `2b - a` needs `a ≤ 2b`
      (a monotonicity lemma for `fib`); a subtraction-free form avoids it.
      Mathlib is probably not needed; revisit only if `grind` gets stuck.
- [ ] New `Fib/Islands.lean`: the islands algorithm. A lazily filled cache of known windows
      ("islands"), one per 10 indices, for indices up to 9999 (about 1000 islands; every query
      is then at most 5 steps from an island). A call for `n` picks the nearest island and
      walks up or down from it with the `Acc` step (`window`, and its inverse
      `(a, b) ↦ (b - a, a)` for walking down). A missing island is computed first, chained
      from the island below it, so the cache is always a prefix of the islands and the first
      large calls fill most of it. Design notes:
      - Pick one convention for what an island stores, e.g. island `j` holds
        `(fib (10 * j), fib (10 * j + 1))`, to avoid off-by-one confusion.
      - Proof obligations: the cache is `Sound` (as in `Memo`); walking down needs the
        inverse lemmas `unwindow (window w) = w` (always) and `window (unwindow w) = w`
        (needs `w.1 ≤ w.2`, from `fib k ≤ fib (k + 1)`); the upward walk reuses `loop_window`.
      - Keep the cache as explicit state threaded through the calls (`StateM`), not a hidden
        global (`IO.Ref`), or the function is no longer pure and the proofs cannot see it.
      - Beyond the cap (n ≥ 10000), fall back to fast doubling (`Fib/Doubling.lean`).
      - Expect small gains: at these sizes every strategy takes microseconds, so this is
        mainly a study of the checkpoint-spacing dial between `Memo` and `Acc`.
