# Rotation quotient for side-twelve Ferudun tilings

These Lean modules establish the orbit exact-cover reduction for the third-turn-fixed tilings of the side-twelve triangular board. The statement is made against the original admitted integer-coordinate model, with no extra assumption restricting the individual piece orbits. [Frozen target](https://github.com/lean4human/L4H-20261227-044557-0CE3-FerudunTriangleTilingSymmetries/blob/d0f0932bf0251a8b52b94eeecc257e910958e432/lean/targets/proposition/Target.lean) · [Alper Ferudun's enumeration](https://github.com/oeis/oeisdata/blob/faa633fea89877e0ae9f325dad0f9609bc33431e/seq/A397/A397706.seq#L4-L6)

## Exact results

- `FerudunRotation.cellKey_size_of_multiple_three` proves that all cell orbits have cardinality three when the side is divisible by three.
- `FerudunRotation.fixedMovedTilingEquivCover` constructs a bijection between turn-fixed tilings whose pieces all move and exact covers by three-piece orbits. It retains the entire orbit as each identity and separately represents its cell-orbit support.
- `FerudunRotation.side_twelve_all_pieces_moved` proves that all pieces of every turn-fixed side-twelve tiling move.
- `FerudunRotation.sideTwelveRotationEquivCover` removes the extra moved-piece hypothesis on side twelve.

A connected invariant piece of twelve cells has four cell orbits. Among paths connecting distinct cells in the same orbit, a shortest such path is simple and cannot repeat a cell-orbit label before its last vertex: a repeated label would provide a shorter such path. Hence it uses at most four edges. Every edge changes each integer coordinate by at most two. The coordinate-sum and common-residue constraints restrict a path of at most four edges to one of nine possible starting cells if the central orbit of (10, 13, 13) is absent. Eighteen small kernel checks rule out reaching either rotated image from those starting cells while avoiding the central orbit. Thus every invariant piece contains that central orbit. Disjointness allows at most one such piece, and counting piece orbits of sizes one and three forces zero invariant pieces when the total is twelve.

The earlier public discussion contains a written topological argument for the one-fixed-piece bound and an independent quotient enumeration. The present proof obtains the bound at side twelve by a different finite geometric argument and connects the exact-cover reduction to the frozen Lean definitions. The 94 count still requires a separate formal enumeration of those covers. [Prior rotation argument and computational replay](https://github.com/lean4human/L4H-20261227-044557-0CE3-FerudunTriangleTilingSymmetries/issues/2#issuecomment-8211949594)

## Reproduction

Use the frozen `lean/targets/proposition/Target.lean` from commit `d0f0932bf0251a8b52b94eeecc257e910958e432` (SHA-256 `52706ad089650f5c73f6de8e4c98bd9eec3b33079563b7aaeec454c192aea168`). The topic pins Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Set `LEAN_PATH` to the directory containing these files and the pinned Lake environment's library path. In that directory, place a copy of the frozen target, then run:

```sh
for module in Target RotationCells RotationQuotient RotationExactCover RotationCoverEquiv \
    RotationPieceCount RotationShortPath RotationKeyCard RotationNeighbor RotationCenterBound \
    RotationTwelvePieces; do
    lean -DwarningAsError=true -o "$module.olean" "$module.lean" || exit $?
done
for module in RotationCells RotationQuotient RotationExactCover RotationCoverEquiv \
    RotationPieceCount RotationShortPath RotationKeyCard RotationNeighbor RotationCenterBound \
    RotationTwelvePieces; do
    leanchecker -v "$module" || exit $?
done
```

The exact files compiled with warnings as errors and passed the independent replay. The axiom audit of `sideTwelveRotationEquivCover` lists propext, Classical.choice and Quot.sound.

Original contribution licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Credits are retained in the source discussion.
