# Rust API checks

These are source proofs of a slice of the library, not a claim about the whole crate or any binary. They are separate from the kernel proofs and from library builds. They add no build dependency or feature to the core.

## Tree split

[Split.lean](Split.lean) checks the Rust `throughput::left_len` and the internal `tree::left_len`. For **every** representable length above 1024 bytes the result is

```
1024 * Blake3.leftCount(ceil(length / 1024))
```

in mathematical integers. It is positive, strictly smaller than the input length and at least the remaining length. At or below 1024, both calls fail the assertion. No kernel, CPU detection, initialization or hash premise. The proof checks the subtractions, division, leading-zero calculation, shift, product, casts and `expect`. It does not assume the split is correct and does not claim to verify the entire walk. See the [C2SP definition](../../../c2sp/BLAKE3/Blake3.lean) and [tree rules](../../../c2sp/BLAKE3/Theorems.lean).

## Generic tree algorithm

[Walk.hash](Walk/Hash.lean) checks all lengths (including zero) at the generic `tree::hash` entry point. Given [seven kernel laws](Walk/Contract.lean), the translated Rust returns successfully and its 32 bytes equal `Blake3.blake3` for the same key, mode and input. This is **not** a proof of a concrete `PlatformKernels`, of every implementation satisfying the Rust trait, or of `TreeHasher::hash`, which also has other paths.

* A [cut](Walk/Cut.lean) describes an ordered cover of a reference subtree. A tip covers one entire subtree. A fork splits at `Blake3.leftCount`. The left row's size is a power of two at least as large as the right's. Pairing can never cross the split too soon, and an odd child carries unchanged. [Chunk intervals](Walk/Chunks.lean) fix the slice and counter, including a partial last chunk. [Encoding](Walk/Codec.lean) distinguishes unrooted CVs from root output.
* [Walk.wide](Walk/Wide.lean) covers nonempty input, room for counters and the prefetch distance, and space for at least `min(degree, chunks)` values. It proves a cut of the node, not merely that the result fits. Recursion decreases the actual byte length. The [scratch proof](Walk/Steps.lean) reconstructs the borrow, showing there is no gap between left and right. The [reduction loop](Walk/Children.lean) strictly decreases the actual live count until two ordered children remain. All three root scratch tiers and both shortcut decisions are checked. The arithmetic endpoint `1024*i + input.len() + ahead` stays fixed at the original length from the root. This is not permission to access bytes beyond a sub-slice.
* The degree must be a power of two in 2..128. Kernels owe correct chunks, pairwise parents including carry, one-chunk and parent roots, and shortcut contracts. A declined shortcut preserves the buffer length. A successful subtree shortcut must supply a proper cut of two to degree slots, full width only on a power-of-two **byte** length. The other shortcut owes the two correct unrooted children. [Walk.shortcut](Walk/Steps.lean) checks the actual Rust guards without assuming `Laws`: the range test alone permits one value on a non-power-of-two length, which is not enough for `children`. [Walk.realized and Walk.five](Walk/Model.lean) build a witness that can use both shortcuts, including three values for five chunks at degree four. This checks consistency, not production code. The hardware kernels, their wrappers, unsafe effects, platform selection and ownership remain separate work.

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

The controls change only disposable copies. A split off by one must stop the proof after successful translation. Removing the short-length assertion in release only must leave the development proof green and stop the release proof. The walk checks must also catch a counter advanced in bytes instead of chunks, stopping at three children, reversing the pair, losing the whole-tree guard and dropping the right length from `ahead`. A timeout or unrelated compilation error is not success.

## Check locally without running a producer's build

With your own trusted copy of [certificate.py](certificate.py), Lean tools and an independently approved `passed.json` for these **reviewed** exports:

```sh
python3 -I -B tools/verify/api/certificate.py /path/to/dev/proof.ndjson "$MY_POLICY" dev
python3 -I -B tools/verify/api/certificate.py /path/to/release/proof.ndjson "$MY_POLICY" release
```

The reader checks the exact export digest, names, axiom inventory and terms, not an attached claim about its origin. Don't get the script or acceptance policy solely from the bundle being checked. To establish correspondence to source, inspect the statement and rerun `check.py` on that source. A certificate passing for one target is not evidence for other targets, or for code inlined or linked into a particular application.

## Trust and maintenance

Trust the specification, Rust/MIR extraction, Charon, Aeneas and its standard library models and the Lean kernel. Only `propext`, `Classical.choice` and `Quot.sound` are admitted as axioms. The extra [prelude](Api/FunsExternal.lean) supplies `TryFrom<u64> for usize` through Aeneas's own checked conversion, a failing (unreachable) formatter and inclusive-range membership (used only for a fresh `usize` range). No Rust implementation is hidden. Assertion failure is modeled; text and unwinding are not. UB checks are not a proof of absence of UB.

For each covered change, a core maintainer should regenerate and record the two profiles on the exact revision, check the assumption list, rerun the controls and measure repair time separately from execution time. Missing or stale evidence leaves coverage open. This command neither posts a status nor modifies a release gate.
