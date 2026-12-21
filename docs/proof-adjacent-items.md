# Proof-Adjacent Items in `fragments-fib-stacks`

The main tactics tutorial covers the tactic language. This companion covers the proof machinery that is *not* tactics but that the repository depends on to work:

1. the `@[simp]` attribute,
2. term-mode proofs,
3. equation-compiler pattern-matching on theorems,
4. embedded `by` blocks in term position,
5. check commands: `#eval`, `#guard`, and `example`.

---

## 1. The `@[simp]` attribute — "register this equation as a simplification rule"

`@[simp]` in front of a theorem adds it to the database that `simp` and `simp_all` use automatically. From `Spec.lean`:

```lean
@[simp] theorem fib_zero : fib 0 = 0 := rfl
@[simp] theorem fib_one  : fib 1 = 1 := rfl
theorem fib_add_two (n : Nat) : fib (n + 2) = fib n + fib (n + 1) := rfl
```

The asymmetry is deliberate and is the interesting part:

- `fib_zero` and `fib_one` are marked `@[simp]` because they are safe, terminating rewrite rules: `fib 0` should always collapse to `0` wherever it appears.
- `fib_add_two` is **not** marked `@[simp]`. It rewrites right-to-left into *more* `fib` calls (`fib n + fib (n+1)`), so as an automatic simp rule it would send `simp [value]` in `Stack.lean` into an infinite unfolding of the tree recursion. Instead, `Stack.lean` passes it *explicitly* where it is wanted:

  ```lean
  cases step_of_next h <;> simp [value, fib_add_two] <;> omega
  ```

**The design rule the repo demonstrates:** a lemma is `@[simp]` if it should fire everywhere unattended, and only then. Anything that expands rather than contracts stays opt-in.

## 2. Term-mode proofs — "no `by`, just a term"

Tactic mode (`by tac`) is one way to write a proof. The other is to write the *proof term itself* after `:=`. The repository uses both, and one module (`Memo.lean`) leans on term mode heavily.

### Anonymous constructors `⟨_, _⟩`

When the goal is a structure or conjunction, `⟨a, b⟩` builds it without naming the constructor. From `Memo.lean`, `cached_returns`:

```lean
    rw [h1]; exact ⟨rfl, sound_set h2 k⟩
```

The goal is the pair "the returned value is `fib k`" and "the table is still sound"; the anonymous constructor pairs a by-computation proof of the first with a lemma application for the second.

### Lambdas as proofs of `∀` / `→`

From `Memo.lean`, `go_returns`, the base cases prove `Returns 0 (go 0)` by feeding `cached_returns` a term-mode proof of `Returns 0 (pure 0)`:

```lean
theorem go_returns : ∀ k, Returns k (go k)
  | 0 => cached_returns (fun _ hs => ⟨rfl, hs⟩)
  | 1 => cached_returns (fun _ hs => ⟨rfl, hs⟩)
```

`Returns` quantifies over all tables, so the proof is a lambda `fun _ hs => ...`: for any table `t` and soundness proof `hs`, running `pure 0` changes nothing (`⟨rfl, hs⟩`).

### A whole theorem as one term

The memoization correctness proof, once `go_returns` exists, needs no tactics at all:

```lean
theorem fibMemo_eq_fib (n : Nat) : fibMemo n = fib n :=
  (go_returns n _ (sound_empty _)).1
```

It is an application of a lemma followed by `.1` (project the first conjunct). Term-mode proofs compose like ordinary functional programs; tactic mode is for when the shape is not yet known.

## 3. Equation-compiler pattern matching on theorems — "case split on the *statement*"

A `theorem` whose statement quantifies over an inductive type can be defined *by pattern matching*, exactly like a function. The equation compiler splits the statement into one clause per constructor, and each clause is a separate proof obligation. The repo uses this for every theorem that recurses structurally, instead of `induction`.

From `Memo.lean`, `go_returns` follows the recursion of `fib` itself:

```lean
theorem go_returns : ∀ k, Returns k (go k)
  | 0 => cached_returns (fun _ hs => ⟨rfl, hs⟩)
  | 1 => cached_returns (fun _ hs => ⟨rfl, hs⟩)
  | k + 2 => cached_returns (fun t hs => by
      obtain ⟨ha, hsa⟩ := go_returns k t hs
      obtain ⟨hb, hsb⟩ := go_returns (k + 1) _ hsa
      simp [StateT.run_bind]
      exact ⟨by rw [ha, hb]; rfl, hsb⟩)
```

Notice the recursive calls `go_returns k` and `go_returns (k + 1)`: the equation compiler generates the well-founded/structural recursion for the *proof*, mirroring the recursion of `go`. The docstring makes the design point: the proof *follows the shape of `fib`*.

From `Stack.lean`, the same pattern for the fuel-bounded driver and its variant theorems:

```lean
theorem drive_value : ∀ (f : Nat) (m : Machine),
    value ((drive f).run m).run.2 = value m
  | 0, _ => rfl
  | f + 1, m => by
      cases h : next m with
      ...
```

```lean
theorem drive_done : ∀ (f : Nat) (m : Machine), weight m ≤ f →
    ((drive f).run m).run.2.todo = []
  | 0, m, h => by
      show m.todo = []
      exact todo_nil_of_weight_zero (by omega)
  | f + 1, m, h => by
      ...
```

Even the relation-to-function bridge is written this way, matching on the *shape of the machine*:

```lean
theorem step_of_next : ∀ {m m' : Machine}, next m = some m' → Step m m'
  | ⟨[], _⟩, _, h => by simp [next] at h
  | ⟨0 :: r, a⟩, _, h => by
      simp only [next, Option.some.injEq] at h; subst h; exact .zero r a
  ...
```

**When to prefer it over `induction`:** when the theorem recurses exactly like the function it is about, and each case has its own clean proof, pattern-matching clauses are more readable than one `induction ... with` block. The `Acc.lean` proof chooses `induction` instead because it needs `generalizing k`; `Stack.lean` and `Memo.lean` choose the equation compiler. Both styles are legitimate; the repo shows the trade-off.

## 4. `by` in term position — "a hole of tactic mode inside a term"

A term-mode proof can open a `by` block anywhere a proof term is expected, not just after `theorem ... :=`. The repository does this in three distinct spots:

**Inside an anonymous constructor**, proving only *one* component tactically, from `Memo.lean`:

```lean
exact ⟨by rw [ha, hb]; rfl, hsb⟩
```

The first conjunct needs two rewrites before it is definitional; the second is already a hypothesis.

**As an inline proof passed as an argument**, from `Stack.lean`, `drive_done`:

```lean
        exact drive_done f m' (by omega)
```

and the final theorem:

```lean
theorem fibStack_eq_fib (n : Nat) : fibStack n (2 ^ n) = fib n :=
  fibStack_of_done n (2 ^ n) (drive_done _ _ (by simp [weight]))
```

Here the entire *argument* of a function call is a tactic proof: `by omega` discharges `weight m' ≤ f` on the spot.

**Inside a `rw` list**, manufacturing an equation whose proof needs a sub-proof, from `Acc.lean`:

```lean
rw [show k + 1 + n = k + (n + 1) by omega] at h
```

`show ... by omega` is a term whose value is the stated equation, proved by a nested tactic block. `rw` accepts any proof of an equation, not just lemma names.

**Dot-notation anonymous constructors** appear in the same positions: `exact .zero r a` in `Stack.lean` writes the `Step.zero` constructor as `.zero`, letting Lean infer the namespace from the expected type; `⟨[n], 0⟩` builds a `Machine` without naming `Machine.mk`. These are term-mode conveniences, not tactics.

## 5. Check commands — `#eval`, `#guard`, `example`

Not proofs, but the repository uses three commands to *check* what the proofs cannot express.

### `example` — "prove it, then throw it away"

`example` states a theorem with no name; the proof is checked and then kept nowhere. `Tests.lean` uses it for anchor checks of the spec:

```lean
example : (List.range 13).map fib = [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144] := by
  decide
```

### `#guard` — "fail the build if this evaluates to false"

`#guard e` elaborates and evaluates `e`; if it is not `true`, the *build fails* (unlike a plain `#eval` that just prints). This is how `Tests.lean` tests the compiled, fast implementations at sizes the kernel could never reach:

```lean
#guard fibAcc 90  == 2880067194370816120   -- last value that fits in 63 bits
#guard fibAcc 100 == 354224848179261915075 -- exercises bignum arithmetic
#guard fibStack 20 (2 ^ 20) == 6765
-- naive `fib 90` would need ~2^90 calls; finishing at all shows the cache is working
#guard fibMemo 90 == 2880067194370816120
```

It also documents the deliberate caveat of the fuel-bounded version: too little fuel silently gives a partial sum rather than an error:

```lean
#guard fibStack 10 1 != fib 10
#guard fibStack 10 0 == 0
```

### `#eval` — "print it, believe nothing"

Plain `#eval` prints a value without any check; it is used only in commented-out scratch lines inside `Acc.lean` and `Stack.lean`:

```lean
-- #eval fibAcc 90              -- 2880067194370816120 (checked in Tests.lean)
-- #eval fibStack 20 (2 ^ 20)   -- 6765 (checked in Tests.lean)
```

Both comments point at `Tests.lean`, because there the same fact is a `#guard` that the CI actually enforces. The division of labor is: theorems prove all `n`; `#guard` checks the compiled artifact runs and is fast; `#eval` is for humans looking around.

## Why these matter to "make the repository work"

None of these items is a tactic, but the tactic proofs in the main tutorial would not succeed without them: `@[simp] fib_zero`/`fib_one` are what the plain `simp` calls rely on; the equation-compiler theorems (`go_returns`, `drive_value`, `drive_done`) are the recursion backbone that tactics only finish; `by` holes glue small tactic proofs into term-mode arguments; and `#guard` is what makes `lake test` a test.