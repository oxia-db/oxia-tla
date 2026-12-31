---
name: tla-spec
description: Rules for the TLA+ specifications of Oxia - folders, modules, models, mutants, names and comments. Use before writing or reviewing anything under spec/.
---

# TLA+ specifications

## Layout

The specification has the shape of the code: servers that pass messages over an unreliable channel.

- `spec/channel/`: the channel, `UnreliableChannel.tla`. The other folders use it.
- `spec/shard/`: what a server does with a shard. Its API is messages.
- `spec/client/`: a client, which calls that API to write and read. Whether its operations are linear is checked here.
- `spec/ctl/`: the coordinator, which calls that API to finish a change, e.g. an election.

In a folder:

- `<Module>.tla`: the actions and the invariants of one concern, e.g. `Leader.tla`.
- `DataServer.tla`, `Client.tla`, `Ctl.tla`: the modules of the folder combined. This is the check that counts: modules
  that are right alone can break together.
- `MC<Module><Case>.tla` and `.cfg`: a model with bounds. It must pass. One that runs several modules is named after
  what it shows, e.g. `MCReplication`.
- `mutants/Mutant<Module><Mistake>.tla` and `.cfg`: a specification broken on purpose. It must be caught.

## Modules

- A role receives only with `Receive` of the channel, and no action depends on a message being absent: a real server
  can't know that.
- Call `Receive` in a conjunct of the action, next to its guard: an error trace then names the action, not `Receive`.
- Model what a real server can do. Where a step is simpler or freer than the code, say so in a comment.
- Put a rule that matters in an operator of its own, e.g. `MajorityHas`, so that a mutant can replace it.
- Say in the header which system model the module assumes: what can fail, and what progress needs. Where a property has
  a term in Raynal's "Fault-Tolerant Message-Passing Distributed Systems", name it, and say where ours differs.
- Use full names, and the same word for the same thing everywhere. Comments say why, not what.
- `Handle<Message>` is a step that a message causes, e.g. `HandleAppend`. A step that a data server does on its own is a
  plain verb, e.g. `SendEntry`.
- A variable that only records what happened, for an invariant, isn't part of the protocol: say so where it is declared.

## Models and mutants

- Every rule has a mutant. A mutant replaces an operator in its `.cfg` (`MajorityHas <- LeaderIsEnough`), or relies on
  something that doesn't hold.
- An invariant must not use the operator that a mutant replaces: the mutant would weaken its own check.
- Check progress as well as safety: a specification that does nothing is safe.
- Use symmetry only for safety, and only between values that are really interchangeable.
- Keep a model small enough to finish. A passing check covers its bounds only: it is evidence, not a proof.
