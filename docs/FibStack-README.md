# State full Recursion in Lean4

## Question

I want to understand the stack idea better [i.e. tackling that a certain algorithm will not stack overflow]. Show me how to do Fibonacci in Lean4 using the StateM but prove its recursion.

## Response by Claude Code

I haven't compiled FibStackSeeder.lean: there's no Lean install in my workspace, and I didn't install one without asking you. Expect some fixes on 4.34.1. The two simp [drive, step, h] lines in drive_succ_none and drive_succ_some are the most likely to break, because they depend on which StateT.run_* / Id simp lemmas your core ships with.

The file has three versions of Fibonacci. The difference between them is where the pending work lives.

1. fib, the spec. Pending work lives on the call stack: n frames deep, and about 2ⁿ calls in total.

2. fibAcc, a StateM accumulator. This is a different algorithm. The state is the window (fib k, fib (k+1)), and loop calls itself only as its last step. Nothing is left pending, so no stack builds up.

The proof is plain induction, but only after generalizing: loop_window states the result for any starting window k, not just 0. Without that, the inductive hypothesis doesn't fit the goal.
Each unrolling is rfl, so this half of the proof needs no monad lemmas.

3. fibStack, a StateM explicit stack. This is the agenda idea from the inference-engine discussion. It runs the same tree recursion as fib, but the call stack becomes a List Nat of pending calls on the heap. "Calling" fib (k+2) means pushing k and k+1.

There's no structural recursion to induct on, so the proof splits the way it would for a real engine:
Invariant (partial correctness): acc + Σ fib todo is the same in every state. So if the stack is empty, acc = fib n (fibStack_of_done).
Variant (termination): give each pending fib k a cost of 2^k. Splitting it into k and k+1 costs 3·2^k < 4·2^k, so every step lowers the total. That makes the starting cost 2^n an upper bound on the number of steps, which turns the fuel-bounded driver into a total-correctness theorem (fibStack_eq_fib).
The code is split on purpose. next is a pure transition function, and every proof about the state is about next. step and drive are thin StateM wrappers around it. Only the two drive_succ_* lemmas connect the monadic layer to the pure one, so if monad simp lemmas break, they break in one place. That's the "functional core, monadic shell" pattern, and it's how you'd structure the inference engine too.

The file only argues that loop and drive compile to loops; it doesn't check. To confirm, look at the compiled IR, e.g. with set_option trace.compiler.ir.result true. That option's name may differ under the new compiler.

## Addenda

See [FibStackSeeder.lean].
