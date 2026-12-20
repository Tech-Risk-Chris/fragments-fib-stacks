# Stacks

A small Lean 4 exercise in **who owns the stack**: four ways to compute Fibonacci,
each proved equal to the plain recursive definition, to show how a recursive algorithm
can be made stack-safe and still be reasoned about.

| Module | Strategy | Where pending work lives | Proof idea |
|---|---|---|---|
| [`Stacks/Fib/Spec.lean`](Stacks/Fib/Spec.lean) | `fib`: tree recursion | the call stack (`n` frames deep, ~2ⁿ calls) | the specification |
| [`Stacks/Fib/Memo.lean`](Stacks/Fib/Memo.lean) | `StateM` memoization | a table with one slot per index `0..n`; each `fib k` computed once, but still `n` frames deep | one invariant: every filled slot `k` holds `fib k` |
| [`Stacks/Fib/Acc.lean`](Stacks/Fib/Acc.lean) | `StateM` accumulator | a sliding window `(fib k, fib (k+1))` in the state; tail call, no stack | induction on a generalized window lemma |
| [`Stacks/Fib/Stack.lean`](Stacks/Fib/Stack.lean) | `StateM` explicit stack | a `List Nat` of pending calls on the heap | invariant (partial correctness) plus variant (fuel `2ⁿ` suffices) |

`Memo`, `Acc` and `Stack` each import only `Spec`, so each can be read on its own.

The explicit-stack version keeps a pure transition function (`next`) separate from its
thin monadic wrapper (`step`, `drive`), so every proof is about the pure part. It is the
pattern you would use for an engine that runs over an explicit agenda.

See [`docs/`](docs/) for the original question and discussion.

## Build

```bash
lake build
```

Requires [elan](https://github.com/leanprover/elan); the Lean version is pinned in
`lean-toolchain`. There are no dependencies.

## Caveat

The proofs show the algorithms are correct, not that `loop` and `drive` compile to
loops. To check that, inspect the compiled IR, e.g. with
`set_option trace.compiler.ir.result true`.

## License

MIT, see [LICENSE](LICENSE).
