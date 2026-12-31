# AGENTS.md

TLA+ specifications of the Oxia distributed consensus protocol. `CLAUDE.md` is a symlink to this file.

`nix develop` gives a shell with TLC and `just`. `just check` checks the quick models and every
mutant, in 1 to 2 minutes. `just check-all` checks every model too: run it before a pull request.

## Skills

The rules are in `.agents/skills/<name>/SKILL.md` (`.claude/skills` is a symlink). Read the skill before you start.

| Before you | Read |
|---|---|
| write or review a specification, a model or a mutant | [tla-spec](.agents/skills/tla-spec/SKILL.md) |
| commit, or open or update a pull request | [pull-request](.agents/skills/pull-request/SKILL.md) |
