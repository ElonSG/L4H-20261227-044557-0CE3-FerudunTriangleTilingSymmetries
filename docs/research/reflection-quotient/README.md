# Reflection symmetry of Ferudun tilings

Alper Ferudun records zero reflection-fixed tilings at sides 3, 12, 24 and 27. This checkpoint gives a Lean reduction to a smaller exact-cover search and independently reproduces those four reflection counts in Rust. The rotation enumeration and finite Lean certificates remain separate parts of the frozen problem. [Ferudun's fixed OEIS record](https://github.com/oeis/oeisdata/blob/faa633fea89877e0ae9f325dad0f9609bc33431e/seq/A397/A397706.seq#L4-L6) · [Admitted Lean statement](https://github.com/lean4human/L4H-20261227-044557-0CE3-FerudunTriangleTilingSymmetries/blob/d0f0932bf0251a8b52b94eeecc257e910958e432/lean/targets/proposition/Target.lean)

## Lean reduction

Coordinate permutations preserve the board, connectivity, congruence and disjoint coverage. Every nonidentity involution of the three coordinates is conjugate to the swap of coordinates zero and one. The theorem `FerudunSymmetry.no_reflections_of_one` transfers the no-fixed-tiling statement for that swap to all three reflections.

The cell with coordinates one, one and three times the side minus two is on the axis. It belongs to a unique piece in a tiling. If the tiling is fixed, that piece is fixed. The theorem `FerudunReflection.invariant_corner` states this for the original integer-cell definitions.

Project every cell to the representative with first coordinate at most its second. The same-residue condition in the board definition keeps adjacent cells from crossing directly between the two open halves. Folding preserves adjacency and the connectivity of a piece. Each orbit of pieces is either a singleton or a pair of disjoint placements. The theorem `FerudunReflection.tiling_gives_reflection_quotient` uses the exact frozen tiling predicate to prove that the folded unions cover the quotient board and are pairwise disjoint.

The computable half-board and weighted growth certificates are in `ReflectionFinite.lean` and `ReflectionSize.lean`. The theorem `FerudunReflection.invariant_corner_enumerated` places every fixed tiling’s corner shape in the enumerator.

## Executed finite checks

The Rust search grows connected weighted sets from the fixed corner in the quotient graph. Axis cells have weight one and off-axis cell pairs have weight two. For each resulting congruence class it enumerates placements by signed coordinate permutations and translations, then evaluates disjoint covers using singleton or pair orbits. Different placement orbits with equal folded supports retain their separate multiplicity.

| Side | Invariant corner shapes | Congruence classes | Cover nodes | Fixed tilings for the swap |
| --- | ---: | ---: | ---: | ---: |
| 3 | 0 | 0 | 0 | 0 |
| 12 | 6 | 6 | 13 | 0 |
| 24 | 480 | 474 | 714 | 0 |
| 27 | 1,283 | 1,264 | 1,351 | 0 |

The same search found one fixed tiling each at sides 1, 4 and 9. A second program traversed all raw equal-size partitions of sides 1 through 4, a total of 1, 3, 280 and 2,627,625 partitions respectively. It checked the original connectivity, congruence and coverage conditions without quotient or corner pruning. Its swap counts were 1, 0, 0 and 1. These computations corroborate the finite counts. The Lean modules certify the reduction and keep the traversal outside the formal result.

From this directory, run:

```sh
rustc --edition 2021 -D warnings -O reflection-count.rs -o reflection-count
./reflection-count 1 2 3 4 6 9 12 24 27
rustc --edition 2021 -D warnings -O BruteSmall.rs -o brute-small
./brute-small
```

## Lean replay

Use Lean 4.35.0 with Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Run the following from this directory in the pinned Mathlib environment. The repository's target SHA-256 is `52706ad089650f5c73f6de8e4c98bd9eec3b33079563b7aaeec454c192aea168`.

```sh
out=$(mktemp -d)
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
(cd ../../../lean/targets/proposition && lean --trust=0 -DwarningAsError=true -o "$out/Target.olean" Target.lean) || exit
for module in Reflection ReflectionQuotient ReflectionCover ReflectionOrbits ReflectionFinite ReflectionSize SymmetryConjugacy ReflectionClasses; do
  lean --trust=0 -DwarningAsError=true -o "$out/$module.olean" "$module.lean" || exit
done
leanchecker -v ReflectionOrbits
leanchecker -v ReflectionSize
leanchecker -v ReflectionClasses
```

The Codex GPT-6 reflection worker developed the corner, folding and exact-cover reductions and wrote the two Rust replays. The coordinator formalized permutation invariance and conjugacy, recompiled the original target and independently reran the Rust checks. The earlier topic thread supplies the rotation replay and the side-three Lean result. [Research discussion](https://github.com/lean4human/L4H-20261227-044557-0CE3-FerudunTriangleTilingSymmetries/issues/2)

The original explanatory text is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean and Rust files use the topic repository's Apache 2.0 license.

## Kernel-checked reflection count at side 12

`FerudunReflection.side_twelve_no_reflection` proves the exact reflection clause of the frozen side-12 statement. It checks the full growth closure formed by 18 weighted corner states and verifies the resulting six terminal shapes. Any reflection-fixed tiling has one of these corner shapes. The checker tests the corresponding short refutation trees against the original placement, orbit and coverage predicates. Conjugacy transfers the result to the other two reflections.

The six certificate terms were generated by `certificate-twelve.rs`. Lean proves the completeness of the relevant finite searches and the soundness of accepting the certificate, then independently evaluates every leaf. The computed reflection results for sides 24 and 27 remain separate from this theorem. The rotation part of the side-12 statement remains outside it.

From this directory run `sh verify-side-twelve.sh /absolute/path/to/pinned-mathlib-project` using the Lean and Mathlib versions given above. The script checks the source manifest, builds all modules against the frozen topic target, and replays the final module in the kernel. Codex GPT-6 developed, generated and checked the new certificates. [Final Lean theorem](ReflectionTwelveComplete.lean#L25-L31)
