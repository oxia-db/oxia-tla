# The modules that the folders share, for the TLA-Library of TLC
library := justfile_directory() / "spec/channel:" + justfile_directory() / "spec/shard:" + justfile_directory() / "spec/shard/models"

# List the available recipes
default:
    @just --list

# Check the quick models, then every mutant: run it while you work
check: (models "quick") mutants

# Check every model, then every mutant: run it before a pull request
check-all: (models "all") mutants

# TLC runs in the folder of the model or the mutant: it ignores the library when the file has a path.
# A model is slow when its .cfg says "Only in check-all". The quick ones take less CPU time with four workers than with all.
# Each spec/<dir>/models/MC<Name>.cfg must pass: the quick ones, or all
models set="all":
    #!/usr/bin/env bash
    set -euo pipefail
    shopt -s nullglob
    for cfg in spec/*/models/MC*.cfg; do
        if [ "{{set}}" = quick ] && grep -q "Only in check-all" "$cfg"; then continue; fi
        dir=$(dirname "$cfg"); name=$(basename "$cfg" .cfg)
        echo "=== $dir/$name: must pass"
        (cd "$dir" && JAVA_TOOL_OPTIONS="-DTLA-Library=$PWD/..:{{library}}" tlc -workers {{ if set == "quick" { "4" } else { "auto" } }} -metadir "$PWD/../../../.tlc/$name" -config "$name.cfg" "$name.tla")
    done

# A mutant is caught within seconds, where the second compiler of Java (TieredStopAtLevel) and more workers only cost.
# Each spec/<dir>/mutants/Mutant<Name>.cfg is broken on purpose and must be caught
mutants:
    #!/usr/bin/env bash
    set -uo pipefail
    shopt -s nullglob
    failed=0
    for cfg in spec/*/mutants/Mutant*.cfg; do
        dir=$(dirname "$(dirname "$cfg")"); name=$(basename "$cfg" .cfg)
        out=$(cd "$dir/mutants" && JAVA_TOOL_OPTIONS="-XX:TieredStopAtLevel=1 -DTLA-Library=$PWD/..:$PWD/../models:{{library}}" tlc -workers 2 -metadir "$PWD/../../../.tlc/$name" -config "$name.cfg" "$name.tla" 2>&1)
        if grep -qE "^Error: (Invariant|Action property|Temporal properties)" <<<"$out"; then
            echo "=== $name: caught: $(grep -m1 -E '^Error: ' <<<"$out")"
        else
            echo "=== $name: NOT CAUGHT"; echo "$out" | tail -5; failed=1
        fi
    done
    exit $failed

# Check one model and show its output, for example: just model channel MCUnreliableChannel
model dir name:
    cd spec/{{dir}}/models && JAVA_TOOL_OPTIONS="-DTLA-Library=$PWD/..:{{library}}" tlc -workers auto -metadir "$PWD/../../../.tlc/{{name}}" -config "{{name}}.cfg" "{{name}}.tla"

# Check one mutant and show its output, for example: just mutant channel MutantUnreliableChannelOnce
mutant dir name:
    cd spec/{{dir}}/mutants && JAVA_TOOL_OPTIONS="-DTLA-Library=$PWD/..:$PWD/../models:{{library}}" tlc -workers auto -metadir "$PWD/../../../.tlc/{{name}}" -config "{{name}}.cfg" "{{name}}.tla"

# Remove checker output
clean:
    rm -rf .tlc states
