# Verified Algorithms in Lean 4

*From Sorting and Graphs to Formally Verified Programs* · isobe · English first edition

The list `[4, 7, 4, 9, 7]` contains a 7 at index 4. Why should a search that returns 4 fail a test? In [Chapter 1](VerifiedAlgorithms/FirstMatch.lean), compare `Hit` with `First` and try the counterexample just below them. The earlier 7 at index 1 changes the specification you need.

This repository contains the book’s 19 Lean modules, 16 worked Proof Lab solutions and executable tests. See the [first-edition errata](ERRATA.md) for corrections and reporting instructions.

## Run the examples

Install Lean’s toolchain manager using the [Lean installation guide](https://lean-lang.org/install/). The [toolchain file](lean-toolchain) selects **Lean 4.36.0**. The first run may download that version. All examples use the standard library.

Download the ZIP from the **Code** menu and unpack it, or clone the repository. Open a terminal in the folder containing `lakefile.toml` and run these commands.

```sh
lean --version
lake build
lake env lean --run Check.lean
lake env lean Labs/Lab01.lean
```

The build checks the library. [Check.lean](Check.lean) then prints axiom dependencies for 100 named theorems and runs the finite tests. Look for `13122 graph comparisons passed.` and the two final search results, `((some 1), 2)` and `(none, 5)`. The tests exercise particular inputs. Each theorem states its own hypotheses and conclusion.

The last command checks the first Proof Lab on its own. A successful check can be silent. Try the problem in the book before opening its solution below. To check every lab in a POSIX shell, run the following loop after the build.

```sh
for file in Labs/Lab*.lean; do
  lake env lean -DwarningAsError=true "$file" || break
done
```

## Read alongside the book

The printed line numbers refer to the module files. Chapter 1 presents the definitions in teaching order. If you type them yourself, follow the starting line numbers in Appendix A. This repository also supplies an [import file](VerifiedAlgorithms.lean) for the whole library and keeps the lab solutions in `Labs/`.

| Chapter | Topic | Lean source | Worked solution |
| ---: | --- | --- | --- |
| 1 | The First Match | [FirstMatch](VerifiedAlgorithms/FirstMatch.lean) | [Lab 01](Labs/Lab01.lean) |
| 2 | Counting Comparisons | [Comparisons](VerifiedAlgorithms/Comparisons.lean) | [Lab 02](Labs/Lab02.lean) |
| 3 | Binary Search with Duplicates | [LowerBound](VerifiedAlgorithms/LowerBound.lean) | [Lab 03](Labs/Lab03.lean) |
| 4 | Halving the Search Interval | [Halving](VerifiedAlgorithms/Halving.lean) | [Lab 04](Labs/Lab04.lean) |
| 5 | An Ordered List Can Be Empty | [Insertion](VerifiedAlgorithms/Insertion.lean) | [Lab 05](Labs/Lab05.lean) |
| 6 | Merge Sort and Termination | [Merge](VerifiedAlgorithms/Merge.lean) | [Lab 06](Labs/Lab06.lean) |
| 7 | Quicksort without Lost Keys | [Pivot](VerifiedAlgorithms/Pivot.lean) | [Lab 07](Labs/Lab07.lean) |
| 8 | Stable Sorting of Records | [Stable](VerifiedAlgorithms/Stable.lean) | [Lab 08](Labs/Lab08.lean) |
| 9 | A Queue from Two Lists | [Queue](VerifiedAlgorithms/Queue.lean) | [Lab 09](Labs/Lab09.lean) |
| 10 | Search Trees and Bounds | [Tree](VerifiedAlgorithms/Tree.lean) | [Lab 10](Labs/Lab10.lean) |
| 11 | A Small Priority Queue | [Priority](VerifiedAlgorithms/Priority.lean) | [Lab 11](Labs/Lab11.lean) |
| 12 | Dynamic Programming by Refinement | [Schedule](VerifiedAlgorithms/Schedule.lean) | [Lab 12](Labs/Lab12.lean) |
| 13 | Paths as Evidence | [Paths](VerifiedAlgorithms/Paths.lean) | [Lab 13](Labs/Lab13.lean) |
| 14 | Breadth-First Search | [Frontier](VerifiedAlgorithms/Frontier.lean) · [Breadth](VerifiedAlgorithms/Breadth.lean) | [Lab 14](Labs/Lab14.lean) |
| 15 | Dijkstra’s Algorithm | [Dijkstra](VerifiedAlgorithms/Dijkstra.lean) | [Lab 15](Labs/Lab15.lean) |
| 16 | A Checkable Route Planner | [Certificate](VerifiedAlgorithms/Certificate.lean) · [Labels](VerifiedAlgorithms/Labels.lean) | [Lab 16](Labs/Lab16.lean) |
| Cover | Six Flips | [Jacket](VerifiedAlgorithms/Jacket.lean) | |

The cover proof follows a path between opposite vertices of a six-dimensional cube. Try changing the order of the six flips. Which part of the argument still rules out a shorter path?
