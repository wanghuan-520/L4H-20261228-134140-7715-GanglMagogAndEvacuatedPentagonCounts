# Width one for the frozen Gangl target

The theorem `GanglWidthOne.target_width_one` gives the exact finite projection cardinality equality of the admitted target for every valid parameter choice with retained width one. It uses the fixed `ganglReflect` and `ganglEvacuate` operations. It first proves bounds on the evacuated first column and realizes every admissible column by evacuating a triangle constant within each column. Reversal then induces an injection between the actual finite projection images and maps one image onto the other.

The width-one counting argument is known. See Biane and Cheballah §5.4 and the topic discussion on the one-column case. This contribution moves the complete width-one statement through the frozen operations and finite-set cardinalities in Lean. [Biane–Cheballah](https://hal.science/hal-01249327v1/file/YCTA4719.pdf) · [Topic discussion](https://github.com/lean4human/L4H-20261228-134140-7715-GanglMagogAndEvacuatedPentagonCounts/issues/2)

In Lean 4.35.0 with the topic's pinned Mathlib on `LEAN_PATH`, build the frozen source and then the proof. Run from the root of the repository.

```sh
work=$(mktemp -d)
lean --trust=0 -DwarningAsError=true -o "$work/Target.olean" lean/targets/proposition/Target.lean
LEAN_PATH="$work:$LEAN_PATH" lean --trust=0 -DwarningAsError=true -o "$work/WidthOne.olean" docs/research/gangl-width-one/WidthOne.lean
LEAN_PATH="$work:$LEAN_PATH" leanchecker WidthOne
```

The verified target SHA-256 is `dcbfdd34c16e4f9dd21c5a2222530697de48e3b3bbe993b55d7eb0d22b352733`. The proof reports the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The general-width proposition remains open. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Local inverse in width two

`WidthTwo.lean` proves that the corrected inverse of the Biane–Cheballah block step restores both columns under the stated local hypotheses. The proof includes the descending and ascending endpoint scans, preservation of smaller inversion positions and monotonicity of the modified second column. The whole iteration and the width-two frozen cardinality equality remain to be verified. [Public correction and finite examples](https://github.com/lean4human/L4H-20261228-134140-7715-GanglMagogAndEvacuatedPentagonCounts/issues/2#issuecomment-8204728921) · [Replay result](width-two-replay.log)
