# Oxia TLA+

TLA+ specifications for the redesign of the [Oxia](https://github.com/oxia-db/oxia) protocol.

The protocol that Oxia runs today is specified in
[`tlaplus/OxiaReplication.tla`](https://github.com/oxia-db/oxia/blob/main/tlaplus/OxiaReplication.tla) of the main repository.

## Specifications

None is written yet. The plan, one part at a time:

| Specification | Covers |
|---|---|
| `spec/shard/OxiaShard.tla` | Replication, writes, reads, election, learners, leadership transfer, shard moving, log reconciliation, snapshots, crashes |
| `spec/reshard/OxiaReshard.tla` | Shard split and merge |
| `spec/client/OxiaClient.tla` | Retries, sessions, notifications |

## Layout

Each folder `spec/<name>/` holds one specification:

- `<Name>.tla`: the specification, with its design written as comments.
- `MC<Name>.tla` and `.cfg`: the base model with bounds. It must pass.
- `MC<Name><Case>.tla` and `.cfg`: more models, for one case each. Each must pass.
- `mutants/Mutant<Name><Mistake>.tla` and `.cfg`: the specification broken on purpose. It must be caught, which shows that the checks can find that mistake.

## Development

Run `nix develop` for a shell with TLC and `just`.

- `just`: list the recipes
- `just check`: check every model, then every mutant
- `just model <dir> <name>`: check one model
- `just mutant <dir> <name>`: check one mutant

A passing check covers only the bounds in its configuration. It is evidence, not a proof.

## License

Apache-2.0. See [LICENSE](LICENSE).
