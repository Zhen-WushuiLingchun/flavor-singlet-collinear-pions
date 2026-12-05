# Rebuild the independent 93-theorem challenge

The challenge is bound to library source commit `16e7f5b580b4b014ef1913d1499a8ce0c57e3cc7`, Lean tree `1b0136f9d04748aeb76b2c73586710fd668748ec`, Lean `4.35.0-rc3` at `470d5ce1400764999581fd26d5d72b00d990b0f4`, and Mathlib at `c55e6e786f49471c72fbddbec5415808896aec1e`. The ordered LeanExport selection in `replay-inputs.json` includes all 93 reviewed theorem names, four quotient builtins, three axioms, and 26 primitives.

The independently elaborated source view contains eight modules. Six sources are also present byte for byte in `lean/`. The `overlay/` directory supplies the following two historical inputs.

| File | Role | SHA-256 |
| --- | --- | --- |
| `Round8FrozenChallenge.lean` | Historical challenge entry point. Eight scalar and three pion-projection targets retain their original names. The other 82 targets are declared with the independently frozen contract types and the established proof witnesses. | `99a8954f26a6a5c0d9704905b25f6d7b19ca8ba60e0cd119271f15228e495816` |
| `YMEYM/HiddenZerosFrozen.lean` | Historical independent batch-two adapter for `docs/contracts/batch2-statements.lean.txt`. It supplies the required imports and namespace and escapes four occurrences of `GL`. | `ecbe8c8d29bbcb36cae7b302dbbb81c28627a09d3eedd6515c12afc28473ad3c` |

The manifest records the source hashes, compilation order, historical object hashes, and exporter arguments. The four original modules imported for the scalar and pion-projection targets are `YMEYM.V118TrustedContracts`, `YMEYM.PionProjectionRegular`, `YMEYM.PionProjectionEndpoint`, and `YMEYM.PionProjectionChannels`. The challenge uses those objects from the pinned compiled library. The rebuild links the compiled dependencies into a fresh view, leaving the eight challenge modules and `YMEYM.Round8ReleaseTargets` out of that view, and elaborates the eight recorded challenge sources with `--trust=0`.

## Check the frozen inputs

Run from the companion repository root with Python 3.11 or later. This checks the pinned library source, all frozen source hashes, and the order of the 93 comparison targets.

```sh
python verification/replay/challenge/rebuild_challenge.py --repo . --check-only
```

## Rebuild the export

Install the Lean toolchain recorded in `lean/lean-toolchain`. Build the pinned library if it has yet to be built. The shell commands below use the Mathlib cache available through the pinned Lake package.

```sh
repo=$(pwd -P)
(cd "$repo/lean" && lake exe cache get)
python "$repo/lean/build.py"
(cd "$repo/lean" && lake env python "$repo/verification/replay/challenge/rebuild_challenge.py" \
  --repo "$repo" --work "$repo/replay-93/challenge-work" \
  --output "$repo/replay-93/challenge.ndjson")
```

Choose a fresh work directory on a filesystem that supports hard links or symbolic links to the compiled library. Use `--hash-only` in place of `--output` to stream the export through SHA-256. The run reports the resulting digest and byte count, the compiler and exporter hashes, and the count of rebuilt and inherited objects whose digests match the historical objects.

The historical challenge contains 96,016 declarations and 1,846,562,758 bytes. Its SHA-256 is `01059e3cf94c5ca04fd95d26d28ae9005d3d3551990b3497e7e30de88c9e355c`. The original exporter was the pinned Windows Lean distribution. A successful rebuild records an exact match to these historical bytes. With `--output`, a differing export is retained at the requested path with the `.partial` suffix.

The packaged entry point was replayed with the existing Windows solution build at the pinned library commit. The eight freshly elaborated challenge objects all matched their historical hashes. Three of the four inherited object hashes also matched. The compiled object for `YMEYM.PionProjectionRegular` had a different hash, and LeanExport reproduced the historical export hash and size exactly.
