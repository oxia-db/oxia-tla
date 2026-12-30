# AGENTS.md

TLA+ specifications of the Oxia protocol. `CLAUDE.md` is a symlink to this file.

`nix develop` gives a shell with TLC and `just`. `just check` checks every model and every mutant.

## Skills

The rules are in `.agents/skills/<name>/SKILL.md` (`.claude/skills` is a symlink). Read the skill before you start.

| Before you | Read |
|---|---|
| write or review a specification, a model or a mutant | [tla-spec](.agents/skills/tla-spec/SKILL.md) |
| commit, or open or update a pull request | [pull-request](.agents/skills/pull-request/SKILL.md) |
