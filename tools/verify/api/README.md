# Rust API checks

These are source proofs of a slice of the library, not a claim about the whole crate or any binary. They are separate from the kernel proofs and from library builds. They add no build dependency or feature to the core.

## Tree split

[Split.lean](Split.lean) checks the Rust `throughput::left_len` and the internal `tree::left_len`. For **every** representable length above 1024 bytes the result is

```
1024 * Blake3.leftCount(ceil(length / 1024))
```

in mathematical integers. It is positive, strictly smaller than the input length and at least the remaining length. At or below 1024, both calls fail the assertion. No kernel, CPU detection, initialization or hash premise. The proof checks the subtractions, division, leading-zero calculation, shift, product, casts and `expect`. It does not assume the split is correct and does not claim to verify the entire walk. See the [C2SP definition](../../../c2sp/BLAKE3/Blake3.lean) and [tree rules](../../../c2sp/BLAKE3/Theorems.lean).

## Run on a fresh checkout

Pilot configuration: `aarch64-apple-darwin`, CPython 3.11+, GNU `timeout` with `-k`, Apple `otool`, Rustup `nightly-2026-11-25` (rustc `739adecd4`, `rustc-dev`, `rust-src`, `llvm-tools`), Cargo cache populated for `tools/release/Cargo.lock`. No Cargo profile, flags, config or compiler overrides. If needed, use a separate populated `CARGO_HOME` with no config files and run in a directory with no parent Cargo config. Use Aeneas `nightly-2026.12.12-b89ab1e` and bundled Charon 0.1.341, including the built `backends/lean` and `.lake/packages` at its manifest revisions. Use the Lean 4.36.0 release (`611c117bf`) with `leanexport` and `leanchecker`. These tools are isolated from the repository's other Lean pins. Do not update those pins.

```sh
export RUSTUP_TOOLCHAIN=nightly-2026-11-25
export AEB=/absolute/path/to/aeneas-release/backends/lean
export LEANBIN=/absolute/path/to/lean-4.36.0/bin
export PATH="$AEB/../..:$LEANBIN:$PATH"
mkdir -p "$HOME/tmp"
python3 -I -B tools/verify/api/check.py "$HOME/tmp/check-01"
python3 -I -B tools/verify/api/controls.py "$HOME/tmp/controls-01"
```

Each command requires a new output directory outside the checkout. The driver builds two clean copies offline using the release lock. It checks development (overflow and UB checks on) and release (off) **independently**. Rust contract checks are off in both. Each proof uses the actual operators it gets. The driver then checks the arithmetic lowering differences without depending on local variable names. `passed.json` is written only after both successes. It records the target, both proof digests, theorem/definition inventories and external correctness hypotheses by claim. These labels are a review aid, not a derivation of assumptions. Read the precise statements for input conditions. The driver does not run the native proofs. Each profile has a `checked.json` with source, compiler and proof fingerprints, `raw/` for LLBC and the original translation, `gen/` for Lean inputs, logs and a `proof.ndjson` kernel export. No template is compiled as axioms.

The controls change only disposable copies. A split off by one must stop the proof after successful translation. Removing the short-length assertion in release only must leave the development proof green and stop the release proof. A timeout or unrelated compilation error is not success.

## Check locally without running a producer's build

With your own trusted copy of [certificate.py](certificate.py), Lean tools and an independently approved `passed.json` for these **reviewed** exports:

```sh
python3 -I -B tools/verify/api/certificate.py /path/to/dev/proof.ndjson "$MY_POLICY" dev
python3 -I -B tools/verify/api/certificate.py /path/to/release/proof.ndjson "$MY_POLICY" release
```

The reader checks the exact export digest, names, axiom inventory and terms, not an attached claim about its origin. Don't get the script or acceptance policy solely from the bundle being checked. To establish correspondence to source, inspect the statement and rerun `check.py` on that source. A certificate passing for one target is not evidence for other targets, or for code inlined or linked into a particular application.

## Trust and maintenance

Trust the specification, Rust/MIR extraction, Charon, Aeneas and its standard library models and the Lean kernel. Only `propext`, `Classical.choice` and `Quot.sound` are admitted as axioms. The extra [prelude](Api/FunsExternal.lean) supplies `TryFrom<u64> for usize` through Aeneas's own checked conversion and a failing (unreachable) formatter. No Rust implementation is hidden. Assertion failure is modeled; text and unwinding are not. UB checks are not a proof of absence of UB.

For each covered change, a core maintainer should regenerate and record the two profiles on the exact revision, check the assumption list, rerun the controls and measure repair time separately from execution time. Missing or stale evidence leaves coverage open. This command neither posts a status nor modifies a release gate.
