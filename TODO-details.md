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


## Fast doubling without Mathlib: prototype result (`Fib/Doubling.lean`)

**Status:** prototyped in a scratch file against Lean v4.37.1 and `Stacks.Fib.Spec` only.
Everything compiles with no `sorry`; `#print axioms fibDoubling_eq_fib` lists only
`propext`, `Classical.choice`, `Quot.sound`. Not added to the project yet.

### Finding: Mathlib is not needed

The worry was that the doubling identities are nonlinear, `omega` rejects them and `ring`
needs Mathlib. Core Lean's **`grind`** tactic has a commutative-ring solver and closes these
goals directly. We therefore do not need a second Mathlib-dependent package, and the
CI/disk cost that came with it. (`grind` was added to core in recent Lean releases; this was
checked on v4.37.1 only.)

### What the proof looks like

1. `fib_add`: `fib (m + n + 1) = fib (m + 1) * fib (n + 1) + fib m * fib n`, by induction on
   `n` generalizing `m`; the step is a `simp only [fib_add_two]` and one `grind`.
2. `fib_odd`, `fib_odd_succ`: the odd-index identities, each a specialization of `fib_add`
   plus `grind`. These are subtraction-free.
3. `fib_even`: `fib (2k) = fib k * (2 * fib (k+1) - fib k)`. This is the only place
   truncated `Nat` subtraction appears. It needs `fib_le_succ` (`fib k ≤ fib (k+1)`, three
   lines); the trick is to name the difference (`obtain ⟨c, hc⟩ : ∃ c, c + fib k = 2 * fib (k+1)`)
   and rewrite, so that `grind` sees only ring arithmetic.
4. `fibPair n = (fib n, fib (n+1))` by strong induction on `n`, splitting on the parity of `n`.
5. `fibDoubling_eq_fib` follows by `simp`.

### Practical findings

- **Guards pass at scale:** `fibDoubling 90`, and the digit counts of `fibDoubling 100000`
  (20899) and `fibDoubling 1000000` (208988). The proofs themselves check in well under a
  second; the million-digit `#guard` takes about 10 s in the interpreter because of bignum
  multiplication, so do not put it in `Tests.lean` as is.
- **Recursion depth is `log n`,** so unlike `Memo` this version is stack-safe in practice.
- **Termination:** `termination_by n` with `decreasing_by omega` is enough for the `n / 2`
  recursion (the `n = 0` test is an `if`, not a pattern).
- **Small traps hit on the way:** the strong-induction principle is `Nat.strongRecOn`
  (`Nat.strong_induction_on` does not exist here); `if_false` is deprecated for `ite_false`;
  after `obtain ⟨k, hk⟩ : ∃ k, k = n / 2`, the goal must be rewritten with `rw [← hk]` as well as
  the induction hypothesis, or `simp only [ih']` silently does not fire.
- **Fallback if `grind` ever gets stuck on a harder identity:** a separate package in a
  subfolder with `require Stacks from ".."` and `require mathlib`, a path-filtered CI
  workflow, and a `lean-toolchain` matching the chosen Mathlib release, so the main project
  stays dependency-free.

<details>
<summary>The proven prototype (about 80 lines)</summary>

```lean
import Stacks.Fib.Spec
namespace Fib.Doubling
open Fib

theorem fib_add (m n : Nat) :
    fib (m + n + 1) = fib (m + 1) * fib (n + 1) + fib m * fib n := by
  induction n generalizing m with
  | zero => simp [fib_one, fib_zero]
  | succ n ih =>
    have h1 := ih (m + 1)
    have h2 := ih m
    have e1 : m + 1 + n + 1 = m + n + 2 := by omega
    have e2 : m + (n + 1) + 1 = m + n + 2 := by omega
    rw [e1] at h1
    rw [e2]
    simp only [fib_add_two] at *
    grind

theorem fib_le_succ (k : Nat) : fib k ≤ fib (k + 1) := by
  cases k with
  | zero => simp
  | succ k => rw [fib_add_two]; omega

theorem fib_odd (k : Nat) : fib (2 * k + 1) = fib k * fib k + fib (k + 1) * fib (k + 1) := by
  have := fib_add k k
  rw [show 2 * k + 1 = k + k + 1 by omega, this]; grind

theorem fib_even (k : Nat) : fib (2 * k) = fib k * (2 * fib (k + 1) - fib k) := by
  have h1 := fib_add k (k + 1)
  have h2 := fib_add_two (2 * k)
  have h3 := fib_odd k
  have h4 := fib_le_succ k
  have e : k + (k + 1) + 1 = 2 * k + 2 := by omega
  rw [e] at h1
  have h5 := fib_add_two k
  obtain ⟨c, hc⟩ : ∃ c, c + fib k = 2 * fib (k + 1) := ⟨2 * fib (k + 1) - fib k, by omega⟩
  have : 2 * fib (k + 1) - fib k = c := by omega
  rw [this]
  grind

def fibPair (n : Nat) : Nat × Nat :=
  if n = 0 then (0, 1) else
    let (a, b) := fibPair (n / 2)
    if n % 2 = 0 then (a * (2 * b - a), a * a + b * b)
    else (a * a + b * b, 2 * a * b + b * b)
termination_by n
decreasing_by omega

def fibDoubling (n : Nat) : Nat := (fibPair n).1

theorem fib_odd_succ (k : Nat) :
    fib (2 * k + 2) = 2 * fib k * fib (k + 1) + fib (k + 1) * fib (k + 1) := by
  have h1 := fib_add k (k + 1)
  have e : k + (k + 1) + 1 = 2 * k + 2 := by omega
  rw [e, fib_add_two k] at h1
  rw [h1]; grind

theorem fibPair_eq (n : Nat) : fibPair n = (fib n, fib (n + 1)) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [fibPair]
    by_cases h0 : n = 0
    · subst h0; simp
    · have ih' := ih (n / 2) (by omega)
      obtain ⟨k, hk⟩ : ∃ k, k = n / 2 := ⟨_, rfl⟩
      rw [← hk] at ih'
      rw [← hk]
      simp only [h0, ite_false, ih']
      have hn : n = 2 * k ∨ n = 2 * k + 1 := by omega
      rcases hn with hn | hn
      · rw [hn]
        simp [fib_even, fib_odd]
      · rw [hn]
        simp [fib_odd, show 2 * k + 1 + 1 = 2 * k + 2 by omega, fib_odd_succ]

theorem fibDoubling_eq_fib (n : Nat) : fibDoubling n = fib n := by
  simp [fibDoubling, fibPair_eq]

#guard fibDoubling 90 == 2880067194370816120
#guard (toString (fibDoubling 100000)).length == 20899
#guard (toString (fibDoubling 1000000)).length == 208988

end Fib.Doubling
```

</details>
