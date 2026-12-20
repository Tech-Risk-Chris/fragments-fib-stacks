# TODO details

Longer notes for ideas that are parked, not scheduled. See [TODO.md](TODO.md) for the list.

## Refactoring proposal: an induction principle for `drive` (`Fib/Stack.lean`)

**Status:** prototyped in a scratch file and compiled against Lean v4.37.1 and the current
`Stack.lean`; not applied. Parked on purpose.

### Observation

`drive_value` and `drive_done` have the same skeleton: induct on the fuel `f`, split on
`next m` into `none` / `some m'`, rewrite with `drive_succ_none` / `drive_succ_some`, and
(in the `some` case) apply the induction hypothesis. Only the property being carried
through differs.

### Proposal

Factor the skeleton into one induction principle, `drive_ind`. `P f m s` relates the fuel
`f`, the start state `m`, and the final state `s`.

```lean
theorem drive_ind (P : Nat → Machine → Machine → Prop)
    (zero : ∀ m, P 0 m m)                                   -- out of fuel
    (halt : ∀ f m, next m = none → P (f + 1) m m)           -- machine stopped
    (go   : ∀ f m m', next m = some m' → ∀ s, P f m' s → P (f + 1) m s) :  -- one step
    ∀ f m, P f m ((drive f).run m).run.2
  | 0, m => zero m
  | f + 1, m => by
      cases h : next m with
      | none    => rw [drive_succ_none f h]; exact halt f m h
      | some m' => rw [drive_succ_some f h]; exact go f m m' h _ (drive_ind P zero halt go f m')
```

The two existing lemmas then become three cases each. The cases are passed as *named
arguments* (`zero`, `halt`, `go`, the names from `drive_ind`'s signature), so no comments
are needed to say which case is which:

```lean
theorem drive_value (f : Nat) (m : Machine) : value ((drive f).run m).run.2 = value m :=
  drive_ind (fun _ m s => value s = value m)
    (zero := fun _ => rfl)
    (halt := fun _ _ _ => rfl)
    (go   := fun _ _ _ h _ ih => ih.trans (next_value h))
    f m

theorem drive_done (f : Nat) (m : Machine) (hw : weight m ≤ f) :
    ((drive f).run m).run.2.todo = [] :=
  drive_ind (fun f m s => weight m ≤ f → s.todo = [])
    (zero := fun _ hw => todo_nil_of_weight_zero (by omega))
    (halt := fun _ _ hn _ => todo_nil_of_next_none hn)
    (go   := fun _ _ _ hn _ ih hw => ih (by have := next_weight hn; omega))
    f m hw
```

**Style note.** An alternative is a tactic block with one `case` per obligation
(`refine drive_ind P ?zero ?halt ?go f m` followed by `case zero => …`), which lets each case
name its variables where they are used. Named arguments are preferred here as the more
conventional Lean 4 style; the `case` form reads better when a case needs several lines.
Binders inside each case remain positional in both styles.

### Why not now

- **Not shorter.** The two old proofs are about 18 lines together; the new version is about
  23 (the principle is about 11 lines, each instance about 5). Line count is a poor measure
  here, but there is no payoff yet.
- **Wait for a third use.** With two instances we are guessing at the right abstraction;
  a third `drive` lemma would show what really varies. Each new instance would then cost
  about five lines.
- **One more abstraction to learn.** `P f m s` (fuel, start state, final state) takes some
  reading the first time.

### Trigger

Apply it when a third lemma with this skeleton appears. The most likely source is the
`fibStackOpt` work in [TODO.md](TODO.md) (the checked `Option Nat` variant), which will
touch `drive` and its lemmas.

### Related, already done

The case split on `todo` (`0` / `1` / `k + 2`) was deduplicated with the `Step` relation and
`step_of_next` in `Stack.lean`; `next_value` and `next_weight` now just `cases` on a `Step`.
