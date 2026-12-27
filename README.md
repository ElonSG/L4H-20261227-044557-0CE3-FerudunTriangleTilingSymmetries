# Symmetries of congruent polyiamond tilings at four triangle sizes

## Original statement

For an integer $n\ge1$, take the equilateral triangle of side $n$ on the unit triangular grid. Partition its $n^2$ unit triangles into $n$ unlabelled pieces of $n$ cells each. The cells of each piece must be connected by paths across full edges. Any piece must be movable onto any other by a symmetry of the infinite triangular grid, allowing translations, rotations and reflections.

Keep the board fixed. For $n=3,12,24,27$ no tiling is fixed by a reflection of the board. The numbers of tilings fixed by a rotation through $120^\circ$ are respectively $2,94,8,17466$. The inverse rotation fixes the same tilings.

## Source or original work

Alper Ferudun supplied the data, examples and enumeration program for both counting conventions.

## Definitions and assumptions

All cells are used once. Pieces may be nonconvex and may have holes. No marked orientation is imposed on a piece.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Congruent polyiamond tilings of an equilateral triangle

https://raw.githubusercontent.com/oeis/oeisdata/faa633fea89877e0ae9f325dad0f9609bc33431e/seq/A397/A397706.seq

Paper 6b2e5b0ba3bf4a321ae9232c / 3 / root

SHA-256: e70f3461006a2564d86020eb0f0d8b250d2c09fa6b95bba556471b593b9c26b5

Alper Ferudun, OEIS A397706, revision fifty-five, lines four to six, reflection and rotation counts on the fixed triangle.

%N A397706 Number of ways to tile an equilateral triangle of side n in the triangular grid with n congruent polyiamonds, up to rotation and reflection of the triangle.
%C A397706 The triangle of side n consists of n^2 unit triangles, so each of the n pieces is an n-iamond. The pieces are congruent, i.e., each can be moved onto any other by a rotation, reflection and translation of the grid.
%C A397706 A399345 gives the number of tilings of the fixed triangle, not reduced for symmetry. For n = 3, 12, 24 and 27 no tiling has a reflection symmetry, and 2, 94, 8 and 17466 tilings, respectively, have 3-fold rotational symmetry.
