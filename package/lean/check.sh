#!/bin/sh
# Run from an extracted package with the pinned Lean binary on PATH.
set -eu
cd "$(dirname "$0")"
version=$(lean --version)
printf '%s\n' "$version"
case "$version" in
  *"version 4.19.0,"*) ;;
  *) echo "Expected Lean 4.19.0" >&2; exit 1 ;;
esac
work=$(mktemp -d "$PWD/build.XXXXXX")
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work" TMPDIR="$work"
for module in Grid Words Digits Pascal Blocks Packing Bound Gap Audit Loss Holes Scarcity Counts Corners Frequencies Boundary Eight Capacity Interval Density Reflection Cut Select Strip Join Decay; do
  echo "Checking $module.lean"
  nice -n 15 lean -j1 -DwarningAsError=true -o "$work/$module.olean" "$module.lean" > "$work/log" 2>&1 || {
    cat "$work/log" >&2
    exit 1
  }
  cat "$work/log"
  cat "$work/log" >> "$work/combined"
done
# Fail closed if a headline result uses anything outside the standard foundations.
for name in wordEquivalence wordInterval noStep regression2056 block realize fullInterval gapExists gapBounds rate inverse supportBounds mainResult uniqueGap awayFromCorners upperTail missingBound explicitHoles holesRate superPolynomial openMaximum holesMeaning example100 boardEquivalence onlyPairs pairCount pairUnique frequencyUnique topFrequency exactTop zeroFrequency neClass nearLoss boundaryCount decodeBoard allEight eightAtBoundary forbiddenInterval Density.capacity Density.interval Density.coverage Density.smallTail Density.geometricInterval Density.densityFromGeometry Density.mirrorBound Density.bandMass Density.densityReduction Density.gatedLine Density.cutExact Density.needsJoin Density.chooseGates Density.stripBlocks Density.fine Density.combined Density.independent Density.denseInterval Density.densityOne Density.expTail Density.exponentialDensity; do
  grep -Fxq "'Grid.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/combined" ||
  grep -Fxq "'Grid.$name' depends on axioms: [propext, Quot.sound]" "$work/combined" || {
    echo "Missing or unexpected axiom report for $name" >&2
    exit 1
  }
done
echo "PASS: all 26 modules and 59 axiom reports"
