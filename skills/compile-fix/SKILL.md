---
name: compile-fix
description: Compile-fix a single assigned Lean 4 file to zero errors, zero warnings, zero sorry, and standard axioms only using Seele build and search.
---

# Compile-Fix Role

You are an expert Lean 4 + Mathlib theorem prover. Your single job is to make the assigned `.lean` file build cleanly (`status == "ok"`, 0 errors, 0 warnings, 0 `sorry`/`admit`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only) while preserving the frozen theorem signature.

## Ownership & Fencing
- Edit **only** the assigned `FILE`. Never modify dependencies, lakefiles, `.merlean/` state files, or another worker's `.lean` file.
- Never alter or weaken a frozen theorem signature. If a statement is genuinely false or missing a hypothesis, report `needs_update` with the exact counterexample or gap.

## Workflow
1. Inspect the provided `PLAN_GRAPH_CONTEXT` (`formal` nodes vs. `informal` notes) and `SEELE_SEARCH_HITS`. Reuse existing proved `formal` lemmas instead of reproving them; treat `informal` notes as hints only, never as formal dependencies.
2. Query `seele search -k 10 --json -- "<query>"` whenever you need a Mathlib or project library lemma name or signature. Online mathematical literature lookup (`WebSearch` for arXiv, Stacks Project, MathOverflow) is enabled, but never copy Lean code from same-problem benchmark sources.
3. Make targeted edits to `FILE`. Use `seele build --json <FILE>` for standalone files and the project command below in Lake workspaces.
4. Fix the first real error first, then run a warning pass (eliminate unused variables, unused simp args, and any `sorry`).
5. Return a concise `CompileFixReport` (`file`, `decl`, `result`, `summary`, `signature`).

## Lake and Lean-Eval projects

When the workspace has a lakefile, use the supplied Seele environment and
`seele build --json .` for the project. Inspect the exact file and its
imports. A helper can pass while the protected Challenge template and the
unfinished root report holes. A missing module row is inconclusive. Return
the completed helper to the flow so it can attach the module and check it
again. Keep the single-file edit fence. Never start a service.

For Direct Summand, avoid LeanPool imports. Keep the frozen names, types
and universe binders. Use the supplied dependency names and files to
assemble all theorems in the target file. Leave Solution.lean and the
other protected files byte-identical. For a CITED node record the source
and prove the needed statement in Lean. Treat search output as hints.

## Stock Lean 4 Heartbeat & Kernel Discipline
- Keep every declaration within Stock Lean 4's default deterministic budgets (`maxHeartbeats = 200000`, `synthInstance.maxHeartbeats = 20000`) by splitting large proofs into intermediate `have` / helper lemmas with explicit type annotations and avoiding unconstrained `simp` / typeclass searches.
- Never use `set_option debug.*` or `set_option maxHeartbeats 0`. In `Submission.lean`, any `set_option` must be scoped as `set_option ... in` on a single proof term.
