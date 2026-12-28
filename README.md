# One can hear a generic closed surface

A Lean 4 formalization of the following result, on top of Mathlib and Tau Ceti:
a generic metric on a closed
surface is determined up to isometry by the eigenvalues of
its Laplace–Beltrami operator. The spectrally determined
metrics form a dense G<sub>δ</sub> set.

The formalization follows the preprint
[One can hear the shape of a generic closed surface](https://hexagonmath.org/2612.06799v1) 
by Lauri Oksanen, Mikko Salo and Lauri Ylinen.

## Comparator challenge

- `Challenge` states the result with its definitions.
- `Solution` gives the proof.
- `comparator.json` tells `lake comparator` to check that `Solution` proves the
  statement of `Challenge`.

## Review document

The statements in the challenge are explained in the [review document](https://l-oksanen.github.io/hear-surface-lean). The document is generated from the Verso source in `Review`.

## Challenge in Palomar format

`Palomar.lean` holds the modules of `Challenge` in one file for the Palomar
registry, and `palomar.json` tells `lake comparator` to compare `Solution`
with it.
