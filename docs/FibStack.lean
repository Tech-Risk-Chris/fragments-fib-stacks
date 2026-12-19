/-!
# Fibonacci, three ways: who owns the stack?

1. `fib`      – the spec. Tree recursion; the *call stack* holds pending work.
2. `fibAcc`   – `StateM` accumulator. A different algorithm: the state holds a
                sliding window, and the recursion is a tail call, so no stack builds up.
3. `fibStack` – `StateM` explicit stack. The *same* tree algorithm as `fib`, with
                the call stack moved onto the heap as a `List Nat` of pending calls.
                This is the version that matches "run the engine over an explicit agenda".

Proof strategy:
* (2) is proved by ordinary induction on a generalized window lemma.
* (3) has no structural recursion to induct on, so the proof is split the
  classic way:
    - invariant (partial correctness): `acc + Σ fib todo` never changes;
    - variant (termination): `Σ 2^k` over `todo` strictly decreases per step,
      so fuel `2^n` is enough to empty the stack.

Untested against a particular toolchain: the `simp` calls in `drive_succ_*`
are the likeliest to need adjusting.
-/

namespace FibStack

/-! ## 1. Spec -/

def fib : Nat → Nat
  | 0     => 0
  | 1     => 1
  | n + 2 => fib n + fib (n + 1)

@[simp] theorem fib_zero : fib 0 = 0 := rfl
@[simp] theorem fib_one  : fib 1 = 1 := rfl
theorem fib_add_two (n : Nat) : fib (n + 2) = fib n + fib (n + 1) := rfl

/-! ## 2. Accumulator in `StateM` -/

/-- `(a, b) ↦ (b, a + b)` -/
def slide : StateM (Nat × Nat) Unit :=
  modify fun (a, b) => (b, a + b)

/-- `loop n` is in tail position after `slide`, so it compiles to a jump. -/
def loop : Nat → StateM (Nat × Nat) Unit
  | 0     => pure ()
  | n + 1 => do slide; loop n

def fibAcc (n : Nat) : Nat :=
  ((loop n).run (0, 1)).run.2.1

/-- One unrolling is definitional: no monad lemmas are needed. -/
theorem run_loop_succ (n a b : Nat) :
    (loop (n + 1)).run (a, b) = (loop n).run (b, a + b) := rfl

/-- The generalized invariant: started on window `k`, `n` slides reach window `k + n`.
    Generalizing over `k` is what makes the induction go through. -/
theorem loop_window (n k : Nat) :
    (loop n).run (fib k, fib (k + 1)) = pure ((), (fib (k + n), fib (k + n + 1))) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have h := ih (k + 1)
    rw [show k + 1 + n = k + (n + 1) by omega] at h
    rw [run_loop_succ]
    -- `fib k + fib (k+1)` and `fib (k+1+1)` agree by unfolding `fib`
    exact h

theorem fibAcc_eq_fib (n : Nat) : fibAcc n = fib n := by
  have h := loop_window n 0
  simp only [Nat.zero_add] at h
  unfold fibAcc
  show ((loop n).run (fib 0, fib 1)).run.2.1 = fib n
  rw [h]
  rfl

/-! ## 3. Explicit stack in `StateM` -/

/-- The machine state: pending calls (the old call stack), plus the sum of finished ones. -/
structure Machine where
  todo : List Nat
  acc  : Nat

/-- Pure transition function: the functional core. `none` = halted. -/
def next : Machine → Option Machine
  | ⟨[], _⟩            => none
  | ⟨0 :: r, a⟩        => some ⟨r, a⟩              -- fib 0 contributes 0
  | ⟨1 :: r, a⟩        => some ⟨r, a + 1⟩          -- fib 1 contributes 1
  | ⟨(k + 2) :: r, a⟩  => some ⟨k :: (k + 1) :: r, a⟩  -- "call" both children

/-- Monadic shell around `next`. Returns whether a step was taken. -/
def step : StateM Machine Bool := do
  match next (← get) with
  | none   => return false
  | some m => set m; return true

/-- Fuel-bounded driver. Tail-recursive on fuel. -/
def drive : Nat → StateM Machine Unit
  | 0        => pure ()
  | fuel + 1 => do
      let more ← step
      if more then drive fuel else pure ()

def fibStack (n fuel : Nat) : Nat :=
  ((drive fuel).run ⟨[n], 0⟩).run.2.acc

/-! ### Linking the monadic shell to the pure core -/

theorem drive_succ_none (f : Nat) {m : Machine} (h : next m = none) :
    (drive (f + 1)).run m = pure ((), m) := by
  simp [drive, step, h]

theorem drive_succ_some (f : Nat) {m m' : Machine} (h : next m = some m') :
    (drive (f + 1)).run m = (drive f).run m' := by
  simp [drive, step, h]

/-! ### Invariant: partial correctness -/

/-- What the machine "means": finished work plus the value of all pending calls. -/
def value (m : Machine) : Nat := m.acc + (m.todo.map fib).sum

theorem next_value : ∀ {m m' : Machine}, next m = some m' → value m' = value m
  | ⟨[], _⟩, _, h => by simp [next] at h
  | ⟨0 :: r, a⟩, _, h => by
      simp only [next, Option.some.injEq] at h; subst h
      simp only [value, List.map_cons, List.sum_cons, fib_zero]; omega
  | ⟨1 :: r, a⟩, _, h => by
      simp only [next, Option.some.injEq] at h; subst h
      simp only [value, List.map_cons, List.sum_cons, fib_one]; omega
  | ⟨(k + 2) :: r, a⟩, _, h => by
      simp only [next, Option.some.injEq] at h; subst h
      simp only [value, List.map_cons, List.sum_cons, fib_add_two]; omega

theorem drive_value : ∀ (f : Nat) (m : Machine),
    value ((drive f).run m).run.2 = value m
  | 0, _ => rfl
  | f + 1, m => by
      cases h : next m with
      | none   => rw [drive_succ_none f h]; rfl
      | some m' => rw [drive_succ_some f h, drive_value f m', next_value h]

/-- If the stack is empty when the fuel runs out, the answer is right. -/
theorem fibStack_of_done (n fuel : Nat)
    (h : ((drive fuel).run ⟨[n], 0⟩).run.2.todo = []) :
    fibStack n fuel = fib n := by
  have hv := drive_value fuel ⟨[n], 0⟩
  unfold fibStack
  generalize ((drive fuel).run ⟨[n], 0⟩).run.2 = s at h hv ⊢
  obtain ⟨todo, acc⟩ := s
  simp only at h; subst h
  simpa [value] using hv

/-! ### Variant: termination, i.e. how much fuel is enough -/

/-- A pending `fib k` costs `2^k`: splitting it into `k` and `k+1` costs `3·2^k < 4·2^k`. -/
def weight (m : Machine) : Nat := (m.todo.map (2 ^ ·)).sum

theorem next_weight : ∀ {m m' : Machine}, next m = some m' → weight m' < weight m
  | ⟨[], _⟩, _, h => by simp [next] at h
  | ⟨0 :: r, a⟩, _, h => by
      simp only [next, Option.some.injEq] at h; subst h
      simp only [weight, List.map_cons, List.sum_cons, Nat.pow_zero]; omega
  | ⟨1 :: r, a⟩, _, h => by
      simp only [next, Option.some.injEq] at h; subst h
      simp only [weight, List.map_cons, List.sum_cons, Nat.pow_one]; omega
  | ⟨(k + 2) :: r, a⟩, _, h => by
      simp only [next, Option.some.injEq] at h; subst h
      have := Nat.two_pow_pos k
      simp only [weight, List.map_cons, List.sum_cons, Nat.pow_succ]; omega

theorem todo_nil_of_weight_zero : ∀ {m : Machine}, weight m = 0 → m.todo = []
  | ⟨[], _⟩, _ => rfl
  | ⟨x :: r, _⟩, h => by
      have := Nat.two_pow_pos x
      simp only [weight, List.map_cons, List.sum_cons] at h; omega

theorem todo_nil_of_next_none : ∀ {m : Machine}, next m = none → m.todo = []
  | ⟨[], _⟩, _ => rfl
  | ⟨0 :: _, _⟩, h | ⟨1 :: _, _⟩, h | ⟨(_ + 2) :: _, _⟩, h => by simp [next] at h

theorem drive_done : ∀ (f : Nat) (m : Machine), weight m ≤ f →
    ((drive f).run m).run.2.todo = []
  | 0, m, h => by
      show m.todo = []          -- zero fuel: the state comes back unchanged
      exact todo_nil_of_weight_zero (by omega)
  | f + 1, m, h => by
      cases hn : next m with
      | none   => rw [drive_succ_none f hn]; exact todo_nil_of_next_none hn
      | some m' =>
        rw [drive_succ_some f hn]
        have := next_weight hn
        exact drive_done f m' (by omega)

/-- Total correctness, with fuel `2^n`: an upper bound on the number of steps. -/
theorem fibStack_eq_fib (n : Nat) : fibStack n (2 ^ n) = fib n :=
  fibStack_of_done n (2 ^ n) (drive_done _ _ (by simp [weight]))

/-! ## Sanity checks -/

#eval fibAcc 90              -- 2880067194370816120
#eval fibStack 20 (2 ^ 20)   -- 6765

end FibStack
