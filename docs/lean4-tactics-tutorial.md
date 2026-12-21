# Lean 4 Tactics in `fragments-fib-stacks`

A tour of every tactic used to make [fragments-fib-stacks](https://github.com/Tech-Risk-Chris/fragments-fib-stacks) compile, ordered from the simplest to the most complex. Each tactic is illustrated with a real proof from the repository.

## What the repository proves

`fragments-fib-stacks` implements Fibonacci four ways and proves that three of them compute exactly what the plain recursive specification does:

| Module | Algorithm | Main theorem |
| --- | --- | --- |
| `Stacks/Fib/Spec.lean` | `fib`, plain tree recursion | the specification itself |
| `Stacks/Fib/Memo.lean` | recursion through a `StateM` cache | `fibMemo_eq_fib` |
| `Stacks/Fib/Acc.lean` | tail-recursive sliding window | `fibAcc_eq_fib` |
| `Stacks/Fib/Stack.lean` | explicit heap stack + fuel | `fibStack_eq_fib` |

## How to read a tactic proof

When you write `theorem foo : goal := by tac`, you enter **tactic mode**. The proof state has:

- a **goal**: the proposition still to be proved (shown after a `⊢` symbol), and
- **hypotheses**: named facts already available, listed above the goal.

Every tactic below either changes the goal, changes the hypotheses, splits one goal into several, or closes the goal entirely. When all goals are closed, the proof is done.

---

## Level 1: One-word proofs

### 1. `rfl` — "both sides compute to the same thing"

The simplest possible proof: the two sides of the equation are *definitionally equal*, meaning the kernel can turn one into the other just by unfolding definitions and evaluating.

From `Spec.lean`:

```lean
theorem fib_add_two (n : Nat) : fib (n + 2) = fib n + fib (n + 1) := rfl
```

`fib (n + 2)` unfolds (by the third equation of `fib`) to `fib n + fib (n + 1)`, so the goal is true by computation alone. No induction, no cases, nothing.

The repo relies on `rfl` more than it may appear. In `Acc.lean`, one full unrolling of the tail-recursive loop is also definitional:

```lean
theorem run_loop_succ (n : Nat) (w : Nat × Nat) :
    (loop (n + 1)).run w = (loop n).run (window w) := rfl
```

**When to reach for it:** always try `rfl` first. It costs nothing and surprisingly deep goals close this way.

### 2. `decide` — "let the kernel evaluate the closed expression"

If the statement has no variables, the kernel can just *compute* the answer and check both sides are literally equal.

From `Tests.lean`:

```lean
example : fib 20 = 6765 := by decide
```

`fib 20` is a closed expression, so `decide` evaluates both sides to a number and compares.

**Watch out:** `decide` only works on decidable, variable-free (or instance-decidable) propositions, and evaluation can blow up. The spec's `fib 30` is already too slow, which is exactly why `Tests.lean` anchors only small values this way.

---

## Level 2: Handing over a term

### 3. `exact` — "here is the proof, done"

`exact t` closes the goal if the term `t` has exactly the goal's type. It is the bridge between tactic mode and term mode: you can stop tacticking and just supply the answer.

From `Memo.lean`, in `sound_set`, the branch where the slot we inspect was *not* the one we wrote:

```lean
  · exact hs j v h
```

The goal in that branch is exactly the statement `hs j v h` produces, so we hand it over. From `Stack.lean`, the same idea with an anonymous constructor:

```lean
  subst h; exact .zero r a
```

**Note:** `exact` demands the type matches up to definitional equality. If you get an `exact` failure with a term you *know* is right, try `show` (tactic 5) first to reshape the goal into the form your term has.

### 4. `intro` — "name the assumptions"

For a goal of the form `∀ x, P x` or `P → Q`, `intro` turns the quantifier or premise into a named hypothesis.

From `Memo.lean`:

```lean
theorem sound_empty (n : Nat) : Sound (Array.replicate n none) := by
  intro k v h
  simp [Array.getElem?_replicate] at h
```

The goal after `Sound (Array.replicate n none)` unfolds to `∀ k v, ... → ...`. `intro k v h` names all three at once, and then the goal is closed by working on the (now contradictory) hypothesis `h` with `simp ... at h`.

**Mental model:** `intro` moves information from the goal (things you promised to prove for *all* values) into the context (things you *have* for particular values).

---

## Level 3: Reshaping the state without proving anything

### 5. `show` — "restate the goal in a definitionally equal form"

`show` replaces the goal with another proposition that is definitionally equal to it. It proves nothing; it just makes the goal readable, or puts it in the shape your next tactic expects.

From `Acc.lean`, `fibAcc_eq_fib`:

```lean
  show ((loop n).run (fib 0, fib 1)).run.2.1 = fib n
```

`fibAcc n` *is* `((loop n).run (0, 1)).run.2.1` by definition, and `0`/`1` are `fib 0`/`fib 1` by `rfl`, so the `show` is legal. After it, the goal mentions `loop` directly and the next rewrite (`rw [h]`) can fire.

From `Stack.lean`, `drive_done`, the zero-fuel case, used purely for readability:

```lean
  | 0, m, h => by
      show m.todo = []          -- zero fuel: the state comes back unchanged
      exact todo_nil_of_weight_zero (by omega)
```

### 6. `unfold` — "open up a definition literally"

`unfold f` replaces `f` in the goal by its definition body. It is the blunt cousin of `show`: rather than restating the whole goal, you expand one named definition.

From `Acc.lean`:

```lean
  unfold fibAcc
```

and from `Stack.lean`, `fibStack_of_done`:

```lean
  unfold fibStack
```

**Watch out:** `unfold` can make goals huge and can fail if the definition is matched by reducible-unfolding restrictions. If a more surgical change is needed, prefer `show` or `simp only [f]`.

---

## Level 4: Rewriting with equations

### 7. `rw` — "rewrite using this equation"

`rw [h]`, where `h : a = b`, replaces `a` by `b` in the goal. With `at h'` it rewrites inside another hypothesis instead. Several equations can be chained in one `rw`, applied left to right.

From `Memo.lean`, `sound_set`, rewriting inside a hypothesis with a library lemma:

```lean
theorem sound_set {t : Table} (hs : Sound t) (k : Nat) :
    Sound (t.setIfInBounds k (some (fib k))) := by
  intro j v h
  rw [Array.getElem?_setIfInBounds] at h
```

From `Acc.lean`, `loop_window`, chaining two lemmas in the goal (first unroll one loop step, then push the window one step along the Fibonacci recurrence):

```lean
    rw [run_loop_succ, window_fib]
    exact h
```

The same proof shows the fanciest form: rewriting with an equation that is *itself proved inline* with a nested `by omega`:

```lean
    have h := ih (k + 1)
    rw [show k + 1 + n = k + (n + 1) by omega] at h
```

`k + 1 + n` and `k + (n + 1)` are equal but not syntactically, so the `show ... by omega` manufactures the missing equation on the spot.

**Watch out:** `rw` works syntactically. If nothing seems to happen, the goal's expression does not literally contain the left-hand side; use `show`, or massage with `simp` first.

### 8. `subst` — "eliminate a variable that is defined to equal something"

If a hypothesis says `x = e` (or `e = x`) and `x` is a local variable, `subst` removes `x` from the proof state entirely, replacing it by `e` everywhere. It is `rw` plus garbage collection: no trace is left.

From `Memo.lean`, `sound_set` (after `rename_i hk`, the hypothesis `hk : j = k` says the slot we look at *is* the one we wrote):

```lean
    rename_i hk
    subst hk
```

From `Stack.lean`, `step_of_next`, where `h : ⟨r, a⟩ = m'` collapses the matched machine into the conclusion:

```lean
  | ⟨0 :: r, a⟩, _, h => by
      simp only [next, Option.some.injEq] at h; subst h; exact .zero r a
```

---

## Level 5: Automation buttons

### 9. The `simp` family — "simplify everything that has a simplification rule"

`simp` rewrites the goal using a large trusted database of simplification lemmas (plus any lemmas you pass explicitly). It is the workhorse of the whole repository, in four variants:

- **`simp [h]`** — simplify, additionally using lemma/hypothesis `h`. From `Memo.lean`:

  ```lean
  simp [cached, hk]
  ```

  This unfolds `cached` by its definition and rewrites with the case hypothesis `hk : t[k]? = none`, turning a `StateM` bind into something concrete.

- **`simp only [l1, l2]`** — use *only* the listed lemmas, no database. From `Stack.lean`:

  ```lean
  simp only [next, Option.some.injEq] at h
  ```

  This extracts the payload of `h : next m = some m'` without letting full `simp` wander off.

- **`simp ... at h`** — simplify inside hypothesis `h`. From `Memo.lean`:

  ```lean
  simp [Array.getElem?_replicate] at h
  ```

  A lookup in a replicated table is `none`, so `h` becomes impossible (`none = some (some v)`) and `simp` closes the goal from the contradiction.

- **`simp_all`** — simplify the goal using *all* hypotheses at once. From `Memo.lean`:

  ```lean
  split at h <;> simp_all
  ```

- **`simpa [l] using h`** — simplify the goal and the hypothesis `h` with lemma list `l`, then close the goal with `h`. Sugar for "it is the same statement after simplification". From `Stack.lean`, `fibStack_of_done`:

  ```lean
  simpa [value] using hv
  ```

  `hv` says `value s = value ⟨[n], 0⟩`; after unfolding `value` on both sides and using the now-known shape of `s`, it is literally the goal.

**When to reach for it:** when the goal is a definitional mess that *should* collapse (monadic runs, `List.sum` over concrete constructors, contradictory `Option` equalities).

### 10. `omega` — "close any linear-arithmetic fact"

`omega` proves goals (and refutes contradictions) about integers and naturals using only `+`, `-`, multiplication by constants, and order comparisons. You never prove arithmetic by hand; you press the button.

From `Stack.lean`, `next_value`, it mops up the arithmetic residue left after `simp` has unwound the value function:

```lean
theorem next_value {m m' : Machine} (h : next m = some m') : value m' = value m := by
  cases step_of_next h <;> simp [value, fib_add_two] <;> omega
```

From `Stack.lean`, `next_weight`, the `two` case: after `simp [weight, Nat.pow_succ]`, the goal is an inequality between sums of powers of two, and the positivity fact `Nat.two_pow_pos k` has been added as an anonymous `have`:

```lean
  | two k r a =>
    have := Nat.two_pow_pos k
    simp [weight, Nat.pow_succ]; omega
```

It even appears as a whole inline proof in term position, from `drive_done`:

```lean
        exact drive_done f m' (by omega)
```

**Watch out:** `omega` does not do multiplication of two variables, exponentials, or division. That is why the proof of `next_weight` first converts `2^(k+2)` into `2·2^(k+1)` via `Nat.pow_succ` before `omega` can finish.

---

## Level 6: Multiple goals at once

### 11. `·` — "focus on one goal"

A proof step (like `cases`) can split one goal into several. The `·` (bullet) focuses the tactic block that follows on exactly one goal, in order. It is not a tactic itself; it is goal bookkeeping.

From `Memo.lean`, `sound_set`: after `rw` and `split at h` there are two cases, handled by two bullets:

```lean
  rw [Array.getElem?_setIfInBounds] at h
  split at h
  · rename_i hk
    subst hk
    split at h <;> simp_all
  · exact hs j v h
```

**Rule:** use a bullet as soon as you have more than one goal, so each case's tactic block stays visually attached to its goal.

### 12. `cases` — "split on the shape of a value"

`cases e` performs case analysis on an inductive value: one new goal per constructor, with the constructor's arguments added as hypotheses. With `| name args => ...` you name and destructure each case.

From `Memo.lean`, `cached_returns`, splitting on what the table lookup produced:

```lean
  cases hk : t[k]? with
  | none =>
    ...
  | some o =>
    cases o with
    | none => ...
    | some v =>
      simp [cached, hk]
      exact ⟨hs k v hk, hs⟩
```

Two features worth noticing:

- **The equation form `cases hk : t[k]?`**: it does case analysis *and* keeps the resulting fact `hk : t[k]? = none` (or `= some v`) as a hypothesis. That hypothesis is then fed to `simp [cached, hk]` so the monadic computation can be unfolded in exactly this branch.
- **Nested cases**: `some o` still needs a second split to know whether the slot was `none` (empty) or `some v` (filled).

From `Stack.lean`, `drive_value`, the same equation form on the pure transition function:

```lean
  | f + 1, m => by
      cases h : next m with
      | none   => rw [drive_succ_none f h]; rfl
      | some m' => rw [drive_succ_some f h, drive_value f m', next_value h]
```

And from `next_weight`, case analysis on a *Step* relation, naming the case arguments directly:

```lean
  cases step_of_next h with
  | zero r a => simp [weight]
  | one r a => simp [weight]
  | two k r a =>
    have := Nat.two_pow_pos k
    simp [weight, Nat.pow_succ]; omega
```

### 13. `split at h` — "case-split on the `match`/`if` inside a hypothesis"

When a *hypothesis* contains a `match` or `if` expression, `split at h` creates one goal per branch of that match, each with the branch condition added.

From `Memo.lean`, `sound_set`: after the `rw`, hypothesis `h` contains the definition of `setIfInBounds`, which matches on whether `k` is in bounds:

```lean
  split at h
  · rename_i hk
    subst hk
    split at h <;> simp_all
  · exact hs j v h
```

The first branch is "we wrote slot `k`" (the stored value is `some (fib k)`, and the goal becomes about `fib j` with `j = k`); the second is "we touched a different slot", where the old soundness hypothesis still applies.

**Watch out:** plain `split` (no `at`) splits a match in the *goal*. `split at h` is the hypothesis version, and here it is what exposes the in-bounds test hidden inside `Array.setIfInBounds`.

### 14. `rename_i` — "give a name to the nameless"

Some tactics (`split`, `cases`, `rintro`, ...) introduce hypotheses whose names Lean picks and shows as inaccessible (`x✝`, `hk✝`). You cannot write those names. `rename_i hk` replaces the newest inaccessible name with a real one so you can use it in later tactics.

From `Memo.lean`, `sound_set`, right after `split at h`:

```lean
  · rename_i hk
    subst hk
```

The split introduced the in-bounds assumption `k < t.size` as an inaccessible name; `rename_i hk` makes it usable, and `subst hk` then plugs `k` into `j`'s place.

**Rule of thumb:** if the proof state shows a `✝` name you need, `rename_i` it; never try to type `✝`.

### 15. `obtain` — "destructure a value, and name what comes out"

`obtain ⟨p1, p2⟩ := h` takes a hypothesis whose type is a structure, conjunction, or existential and extracts its components under the names in the pattern. The hypothesis is consumed.

From `Memo.lean`, `cached_returns`. `hc t hs` is a proof of a conjunction of two facts (the returned value is `fib k`, and the new table is sound), and `obtain` splits it:

```lean
  | none =>
    obtain ⟨h1, h2⟩ := hc t hs
    simp [cached, hk]
    rw [h1]; exact ⟨rfl, sound_set h2 k⟩
```

From `Stack.lean`, `fibStack_of_done`, destructuring the machine state itself (a `Machine` is a structure with fields `todo` and `acc`):

```lean
  generalize ((drive fuel).run ⟨[n], 0⟩).run.2 = s at h hv ⊢
  obtain ⟨todo, acc⟩ := s
```

**Mental model:** `obtain` is `intro` for data you already have in a hypothesis: instead of proving components, you take them apart.

---

## Level 7: Facts on the side and the big structural moves

### 16. `have` — "add an intermediate fact"

`have h : T := proof` (or `have h := term` to infer the statement) adds a new hypothesis without touching the goal. Use it to name a stepping stone: a specialized induction hypothesis, or a library lemma instantiated for the current situation.

From `Acc.lean`, `loop_window`, *specializing the induction hypothesis to the next window*:

```lean
  | succ n ih =>
    have h := ih (k + 1)
    rw [show k + 1 + n = k + (n + 1) by omega] at h
    rw [run_loop_succ, window_fib]
    exact h
```

The induction hypothesis `ih` speaks about *any* starting window; `have h := ih (k + 1)` instantiates it for the window one step along, which is exactly what the next rewrites produce.

From `Stack.lean`, instantiating a lemma for a concrete machine and capturing a positivity fact:

```lean
  have hv := drive_value fuel ⟨[n], 0⟩
```

```lean
  have := Nat.two_pow_pos k
```

The last form (`have` with no name) lets Lean name it; you then refer to it as `this`.

### 17. `induction ... generalizing ... with` — "the structural backbone"

`induction n` splits the goal into the base case and step case, and provides the induction hypothesis (`ih`) for the step. The `with` clause names the cases and their arguments. This is the largest tactic in the repository, used exactly once, where it carries the whole correctness proof of the accumulator version.

From `Acc.lean`:

```lean
theorem loop_window (n k : Nat) :
    (loop n).run (fib k, fib (k + 1)) = pure ((), (fib (k + n), fib (k + n + 1))) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have h := ih (k + 1)
    rw [show k + 1 + n = k + (n + 1) by omega] at h
    rw [run_loop_succ, window_fib]
    exact h
```

The crucial word is **`generalizing k`**. The theorem quantifies over *both* `n` and `k`, but the induction is on `n` only. When recursing, the window moves from `k` to `k + 1`, so the induction hypothesis must be available for *every* `k`, not fixed at the starting one. `generalizing k` re-generalizes `k` in the goal before doing the induction, which is what makes `ih (k + 1)` in the next line legal. The module docstring says it plainly: *"Generalizing over `k` is what makes the induction go through."*

Inside the step case, the tactic flow is the lesson: `have` the specialized IH, massage its arithmetic shape with `rw [show ... by omega]`, then `rw` the goal down to it and `exact h`.

### 18. `generalize ... at ... ⊢` — "abstract a big expression into a variable"

`generalize e = x` replaces the expression `e` everywhere in the goal with a fresh variable `x`, adding `x` as a hypothesis. With `at h hv ⊢` it does so in the listed hypotheses *and* the goal.

From `Stack.lean`, `fibStack_of_done`: the final state of the machine is a huge expression `((drive fuel).run ⟨[n], 0⟩).run.2` that appears in three places. To reason about it structurally, it is replaced wholesale by a fresh variable `s`:

```lean
theorem fibStack_of_done (n fuel : Nat)
    (h : ((drive fuel).run ⟨[n], 0⟩).run.2.todo = []) :
    fibStack n fuel = fib n := by
  have hv := drive_value fuel ⟨[n], 0⟩
  unfold fibStack
  generalize ((drive fuel).run ⟨[n], 0⟩).run.2 = s at h hv ⊢
  obtain ⟨todo, acc⟩ := s
  simp only at h; subst h
  simpa [value] using hv
```

Once `s` is a plain variable, `obtain ⟨todo, acc⟩ := s` can take the machine apart, `h` becomes `todo = []`, and the value equation `hv` can be simplified to the goal. Note `⊢` in the location list: it means "and in the goal too", so all three occurrences are replaced consistently.

**Watch out:** `generalize` is the right move when one expression appears repeatedly and you need its *shape* (a structure with fields) rather than its definition. It is the "let me name that thing" move that turns unreadable proofs into readable ones.

### 19. `<;>` — "apply the next tactic to *every* goal produced"

The combinator `t1 <;> t2` runs `t2` on *all* goals produced by `t1`. It composes: `a <;> b <;> c` feeds every goal from `a` through `b`, then every survivor through `c`. It turns "same finishing move in every case" into one line.

From `Memo.lean`, `sound_set`, splitting on the hidden `match` in a hypothesis and sweeping every resulting case with `simp_all`:

```lean
  split at h <;> simp_all
```

From `Stack.lean`, `next_value`, the whole proof is three moves, each applied to every case: take the cases, unfold `value` with the simp set, close the arithmetic:

```lean
theorem next_value {m m' : Machine} (h : next m = some m') : value m' = value m := by
  cases step_of_next h <;> simp [value, fib_add_two] <;> omega
```

All three `Step` cases (a `0` popped, a `1` popped, a `k+2` split) fall to the same finishing sequence, so instead of writing three bullets, one line says: whatever the case is, simplify, then finish with arithmetic.

**Watch out:** `<;>` is for genuinely uniform cases. In `next_weight` the `two` case needs an extra positivity fact, so the proof *there* uses `cases ... with` and named bullets instead. Choose per proof, not by habit.

---

## Quick reference: tactic to example

| # | Tactic | Example location in the repo |
| --- | --- | --- |
| 1 | `rfl` | `Spec.lean`: `fib_add_two`; `Acc.lean`: `run_loop_succ` |
| 2 | `decide` | `Tests.lean`: `example : fib 20 = 6765 := by decide` |
| 3 | `exact` | `Memo.lean`: `sound_set`; `Stack.lean`: `step_of_next` |
| 4 | `intro` | `Memo.lean`: `sound_empty` |
| 5 | `show` | `Acc.lean`: `fibAcc_eq_fib`; `Stack.lean`: `drive_done` |
| 6 | `unfold` | `Acc.lean`: `fibAcc_eq_fib`; `Stack.lean`: `fibStack_of_done` |
| 7 | `rw` | `Memo.lean`: `sound_set`; `Acc.lean`: `loop_window` |
| 8 | `subst` | `Memo.lean`: `sound_set`; `Stack.lean`: `step_of_next` |
| 9 | `simp` family | `Memo.lean`: `cached_returns`; `Stack.lean`: `fibStack_of_done` (`simpa`) |
| 10 | `omega` | `Stack.lean`: `next_value`, `next_weight`, `drive_done` |
| 11 | `·` (focus) | `Memo.lean`: `sound_set` |
| 12 | `cases` | `Memo.lean`: `cached_returns`; `Stack.lean`: `drive_value`, `next_weight` |
| 13 | `split at` | `Memo.lean`: `sound_set` |
| 14 | `rename_i` | `Memo.lean`: `sound_set` |
| 15 | `obtain` | `Memo.lean`: `cached_returns`; `Stack.lean`: `fibStack_of_done` |
| 16 | `have` | `Acc.lean`: `loop_window`; `Stack.lean`: `next_weight` |
| 17 | `induction ... generalizing ... with` | `Acc.lean`: `loop_window` (the only induction in the repo) |
| 18 | `generalize ... at ... ⊢` | `Stack.lean`: `fibStack_of_done` |
| 19 | `<;>` combinator | `Memo.lean`: `sound_set`; `Stack.lean`: `next_value` |

## Suggested reading order in the repo

1. `Spec.lean` — three `rfl`s; the object every other module must reach.
2. `Acc.lean` — the cleanest proof: one `induction generalizing`, rewrites, done.
3. `Memo.lean` — invariant discipline (`Sound`), `cases` on `Option`, `split at`, `obtain`.
4. `Stack.lean` — everything at once: relation (`Step`), invariant (`value`), variant (`weight`), `generalize`, heavy `omega`.

The companion document [*proof-adjacent-items.md*](proof-adjacent-items.md) covers the non-tactic machinery the repository also relies on: `@[simp]`, term-mode proofs, equation-compiler theorem proofs, and `#guard`.