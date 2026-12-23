# MerLean Flow (`humanfia/merlean-flow`)

MerLean 2.0 (**Lite**, **Heavy**, **Prove**, **Formalize**, **Translate**, and **Paper-Writing**) packaged as standalone [Humanize](https://github.com/humanfia/humanize) flows (`hmz.toml`) backed by **Seele** for Lean 4 + Mathlib kernel verification and semantic search.

## Flows (`hmz.toml`)

| Entry | Description | Max Grade |
| --- | --- | --- |
| `merlean_flow:lite` | NL-first exploration, parallel route scouting, adversarial `skeptic` debate, and optional targeted Seele Lean certificates | `SILVER` (structurally cannot record `GOLD`) |
| `merlean_flow:heavy` | Phase A faithful formalization & target anchor freeze + Phase B multi-route portfolio racing, parallel READY-node `compile-fix`, `explore` scout, cold-start `auditor` checks, and `GOLD` gate | `GOLD` |
| `merlean_flow:formalize` | Extract a supplied NL proof/paper into `PlanStore` and close the full dependency cone in Lean 4 | `GOLD` |
| `merlean_flow:prove` | Fill `sorry`/`admit` in existing Lean 4 files while preserving frozen theorem signatures | `GOLD` |
| `merlean_flow:translate` | Statement-only Lean 4 translation with back-translation & vacuity audit | `UNGRADED` (explicitly unproved) |
| `merlean_flow:paper_writing` | Isolated manuscript composition, `-vN` refinement, and read-only audit preserving recorded grades and declared conditions | Preserves recorded grade |

## Zero-Config 4-Tier Seele Runtime

Every Lean-backed entrypoint boots or connects to Seele automatically via its standard CLI protocol (`seele manager start`, `seele worker start --join <endpoint>`, `seele build [--force] --json <PATH>`, `seele search [-k N] --json [--] <QUERY>`, `SEELE_ENDPOINT`, `SEELE_ACCOUNT`):

1. **Tier 1 (Existing cluster)**: Connects directly if `seele_endpoint` or `SEELE_ENDPOINT` is set.
2. **Tier 2 (Multi-node `EnvPool`)**: If `-e seele_pool=...` is provided, acquires 1 manager node + `seele_workers` worker nodes and releases them cleanly on exit.
3. **Tier 3 (Single `SeeleNode`)**: If `-e seele=...` is provided, runs manager + worker on that node.
4. **Tier 4 (Local ephemeral scratch)**: With no `-e` flags, starts an ephemeral manager + local worker on a `unix://` socket inside `workspace.derive_scratch("seele")`.

## Development & Testing

```bash
uv sync
uv run ruff check .
uv run ruff format --check .
uv run pytest -q
```

## License

Apache-2.0. See [LICENSE](LICENSE).
