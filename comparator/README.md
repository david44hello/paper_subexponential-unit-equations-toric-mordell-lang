# Comparator Challenge Package

This directory contains the frozen statement challenge (`Challenge/Statements.lean`) and configuration (`comparator.json`) for checking all 22 formalized declarations in `ToricUnitEquations.Paper.Statements` against Lean's three standard axioms (`propext`, `Quot.sound`, `Classical.choice`) using `lake comparator` and `lake comparator --paranoid`.

To run Comparator in an isolated copy of `lean/`:
1. Place `Challenge/Statements.lean` at `ToricUnitEquations/Challenge/Statements.lean` inside the isolated checkout.
2. Copy `comparator.json` to the isolated checkout root.
3. Run `lake comparator` and `lake comparator --paranoid`.
