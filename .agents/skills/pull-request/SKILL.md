---
name: pull-request
description: Rules for the commits and pull requests of the Oxia specifications. Use before committing, or opening or updating a pull request.
---

# Commits and pull requests

- Sign off every commit with `git commit -s`.
- One module per pull request, with its models and its mutants.
- An agent opens a pull request as a draft. The contributor marks it ready after reviewing it.
- Describe what the module guarantees, what it leaves out, and the results of `just check-all`: the states of each model,
  and what caught each mutant.
- Say in the description how AI was used. Add no AI trailer to the commits.
