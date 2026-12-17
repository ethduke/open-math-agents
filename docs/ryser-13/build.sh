#!/bin/sh
# Run in this directory with Lean 4.33.1 and Mathlib on LEAN_PATH.
set -eu
export LEAN_PATH=".:${LEAN_PATH:-}"
build() {
    for f in "$@"; do
        printf 'Checking %s\n' "$f"
        lean -j 1 -o "$f.olean" "$f.lean"
    done
}
build RyserProof Orbit Coverage MatrixCoverage Counts Check13 Residual TestMin Literal
build SmallLevels Low LevelThree UpperN CycleEquation Baseline Transition3 Pieces Lemmas Combine
build TPart0 TPart1 TPart2 TPart3 TPart4 TPart5 TPart6 TPart7 TPart8 TPart9 TPart10 TPart11 T3
build Blocks FourthData Parents0 Parents1 Parents2 Parents3 Parents4 Parents5 Merge4 ShapeBound
build Shapes0 Shapes1 Shapes2 ProfData Profile0 Profile1 Profile2 Assemble4 Min4 Shift Flows Net
build Selections Rectangles Marked MarkSum RectCancel LargeT List4 T4Proof LPart0 LPart1 LPart2
build LPart3 LPart4 LPart5 LPart6 LPart7 LPart8 LPart9 LPart10 LPart11 LPart12 LPart13 LPart14
build LPart15 LPart16 LPart17 T4 Bits Bits2 View Drop Canon Invariant Extension ShapeCancel Subs
build ProfileSum Stars Cancellation LargeFive ListFive T5Proof FivePart0 FivePart1 FivePart2
build FivePart3 FivePart4 FivePart5 FivePart6 FivePart7 FivePart8 FivePart9 FivePart10
build FivePart11A FivePart11B FivePart11 FivePart12A FivePart12B FivePart12 FivePart13
build FivePart14A FivePart14B FivePart14 FivePart15A FivePart15B FivePart15 FivePart16
build FivePart17A FivePart17B FivePart17 T5 Latin Frame Unique Sharp Remaining LargeSix ListSix
build T6Proof SixPart0A SixPart0B SixPart0 SixPart1A SixPart1B SixPart1 SixPart2A SixPart2B
build SixPart2 SixPart3A SixPart3B SixPart3 SixPart4A SixPart4B SixPart4 SixPart5A SixPart5B
build SixPart5 SixPart6A SixPart6B SixPart6 SixPart7A SixPart7B SixPart7 SixPart8A SixPart8B
build SixPart8 SixPart9A SixPart9B SixPart9 SixPart10A SixPart10B SixPart10 SixPart11A
build SixPart11B SixPart11 SixPart12A SixPart12B SixPart12 SixPart13A SixPart13B SixPart13
build SixPart14A SixPart14B SixPart14 SixPart15A SixPart15B SixPart15 SixPart16A SixPart16B
build SixPart16 SixPart17A SixPart17B SixPart17 T6 Thin AnyShape FiveRows Routes FifthProof
build FiveA0 FiveA1 FiveA2 FiveA3 FiveA4 FiveA5 FiveA6 FiveA7 FiveA8 FiveA9 FiveA10 FiveA11
build FiveA12 FiveA13 FiveA14 FiveA15 FiveA16 FiveA17 FiveA18 FiveA19 FiveA20 FiveA21 FiveA22
build FiveA23 FiveA24 FiveA25 FiveA26 FiveA27 FiveA28 FiveA29 FiveA30 FiveA31 FiveA32 FiveA33
build FiveA34 FiveA35 FiveA36 FiveA37 FiveA38 FiveA39 FiveA40 FiveA41 FiveA42 FiveA43 FiveA44
build FiveA45 FiveA46 FiveA47 FiveA48 FiveA49 FiveA50 FiveA51 FiveA52 FiveA53 FiveA54 MapFive0
build MapFive1 MapFive2 MapFive3 MapFive4 MapFive5 MapFive6 MapFive7 MapFive8 MapFive9 MapFive10
build MapFive11 MapFive12 MapFive13 MapFive14 MapFive15 MapFive16 MapFive17 MapFive18 MapFive19
build MapFive20 MapFive21 MapFive22 MapFive23 MapFive24 MapFive25 MapFive26 MapFive27 MapFive28
build MapFive29 MapFive30 MapFive31 MapFive32 F5 Finished
